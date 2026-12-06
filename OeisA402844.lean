module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Squares and Rectangles Bounded by the Sides and Diagonals of a Regular Polygon (OEIS A402844)

We prove the conjecture of Pietro Tiaraju Giavarina dos Santos on OEIS A402844: for every `n ≥ 1`,
the count `a402844 n` of squares bounded by the sides and diagonals of a regular `4n`-gon equals
`n ^ 2 * (2 * n - 1) + c(n) + d(n)`, where `c(n) = 0` if `3 ∤ n`, `c(n) = 4 * n * (n - 3) / 3` if
`n ≡ 3 (mod 6)`, and `c(n) = 4 * n ^ 2 / 3` if `6 ∣ n`, while `d(n) = 32 * n` if `15 ∣ n` and `0`
otherwise (`oeis_a402844`). Directly from cyclotomic irreducibility and prime-power fiber slicing,
we establish the complete equal-parity four-cosine vanishing classification including the nine
pentagonal-trigonal orbits at `15 ∣ n` and the three exterior heptagonal-trigonal orbits at
`21 ∣ n` (`four_cosine_vanishing_classification`), nonexistence for `4 ∤ m`
(`boundedSquare_empty_of_not_dvd`), Euclidean similarity invariance
(`boundedSquare_similarity_invariant`), the four-part geometric and chirality decomposition and
order-120 linear recurrence (`a402844_decomposition_and_recurrence`), the exact mod-105 formula
for extended chord-line squares (`extendedSquareCount_eq`), and the exact quintic formulas for
bounded and extended rectangles in all regular polygons (`boundedRectangleCount_eq`).
-/

@[expose] public section

namespace OeisA402844

section

open Finset
open Real (pi_pos cos sin cos_neg cos_pi_sub strictAntiOn_cos)
open Complex (I exp I_ne_zero ofReal_ne_zero ofReal_im conj_ofReal add_re re_ofReal_mul
  norm_conj norm_real real_smul mul_conj normSq_apply)
open Polynomial (X C aeval cyclotomic aeval_X IsRoot coeff_C_mul coeff_X_pow finsetSum_coeff)
open Function (Injective)
open Nat (cast_one cast_ne_zero cast_ofNat Coprime mod_lt mod_add_div mod_eq_of_lt
  add_mul_mod_self_left add_mod_right div_lt_of_lt_mul prime_two prime_three)
open Int (emod_nonneg emod_lt_of_pos emod_add_mul_ediv add_mul_emod_self_right toNat_of_nonneg)

private abbrev cJ : ℂ →+* ℂ := starRingEnd ℂ
private noncomputable abbrev rp : ℝ := Real.pi

/-- Standard complex root of unity `exp(2πi k / N)`. -/
noncomputable def root (N : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (↑k : ℂ) / (↑N : ℂ))

private lemma root_zero (N : ℕ) : root N 0 = 1 := by
  simp [root]

private lemma root_add (N : ℕ) (a b : ℤ) : root N (a + b) = root N a * root N b := by
  unfold root
  rw [← Complex.exp_add]; congr 1; push_cast; ring1

private lemma root_sub (N : ℕ) (a b : ℤ) : root N (a - b) = root N a / root N b := by
  unfold root
  rw [← Complex.exp_sub]; congr 1; push_cast; ring1

private lemma root_neg (N : ℕ) (a : ℤ) : root N (-a) = (root N a)⁻¹ := by
  unfold root
  rw [← Complex.exp_neg]; congr 1; push_cast; ring1

private lemma root_zpow (N : ℕ) (a m : ℤ) : (root N a) ^ m = root N (a * m) := by
  unfold root
  rw [← Complex.exp_int_mul]; congr 1; push_cast; ring1

private lemma root_pow (N : ℕ) (a : ℤ) (m : ℕ) : (root N a) ^ m = root N (a * (m : ℤ)) := by
  simpa using root_zpow N a (m : ℤ)

private lemma root_pow_self {N : ℕ} (hN : N ≠ 0) (a : ℤ) : (root N a) ^ N = 1 := by
  rw [root_pow]; unfold root
  have hNc : (↑N : ℂ) ≠ 0 := cast_ne_zero.mpr hN
  have h : 2 * ↑rp * I * ↑(a * (N : ℤ)) / (↑N : ℂ) = ↑a * (2 * ↑rp * I) := by
    push_cast; field_simp
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma root_ne_zero (N : ℕ) (a : ℤ) : root N a ≠ 0 :=
  Complex.exp_ne_zero _

private lemma root_norm (N : ℕ) (a : ℤ) : ‖root N a‖ = 1 := by
  unfold root
  have h : 2 * ↑rp * I * (↑a : ℂ) / (↑N : ℂ) = ↑(2 * rp * (a : ℝ) / (N : ℝ)) * I := by
    push_cast; ring1
  rw [h]; exact Complex.norm_exp_ofReal_mul_I _

private lemma root_conj (N : ℕ) (a : ℤ) : cJ (root N a) = root N (-a) := by
  unfold root
  set θ : ℝ := 2 * rp * (a : ℝ) / (N : ℝ)
  have h1 : 2 * ↑rp * I * (↑a : ℂ) / (↑N : ℂ) = (↑θ : ℂ) * I := by
    dsimp [θ]; push_cast; ring1
  have h2 : 2 * ↑rp * I * (↑(-a) : ℂ) / (↑N : ℂ) = -((↑θ : ℂ) * I) := by
    dsimp [θ]; push_cast; ring1
  rw [h1, h2, ← Complex.exp_conj]; congr 1; simp [conj_ofReal]

private lemma root_re_im {N : ℕ} (a : ℤ) :
    (root N a).re = cos (2 * rp * (a : ℝ) / (N : ℝ)) ∧
    (root N a).im = sin (2 * rp * (a : ℝ) / (N : ℝ)) := by
  unfold root
  have h : 2 * ↑rp * I * (↑a : ℂ) / (↑N : ℂ) = ↑(2 * rp * (a : ℝ) / (N : ℝ)) * I := by
    push_cast; ring1
  rw [h]; exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

private lemma root_add_neg (N : ℕ) (a : ℤ) :
    root N a + root N (-a) = ((2 * cos (2 * rp * (a : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
  have ⟨hr1, hi1⟩ := root_re_im (N := N) a
  have ⟨hr2, hi2⟩ := root_re_im (N := N) (-a)
  apply Complex.ext
  · simp only [add_re, hr1, hr2, Int.cast_neg, mul_neg, neg_div, cos_neg, Complex.ofReal_re]
    ring1
  · simp only [Complex.add_im, hi1, hi2, Int.cast_neg, mul_neg, neg_div, Real.sin_neg,
      Complex.ofReal_im]
    ring1

private lemma root_two_mul_add_neg {m : ℕ} (hm : 0 < m) (a : ℤ) :
    root (2 * m) a + root (2 * m) (-a) = ((2 * cos (rp * (a : ℝ) / (m : ℝ)) : ℝ) : ℂ) := by
  rw [root_add_neg]; congr 3
  have : (m : ℝ) ≠ 0 := by positivity
  push_cast; field_simp

private lemma root_eq_one_iff {N : ℕ} (hN : 0 < N) (a : ℤ) :
    root N a = 1 ↔ (N : ℤ) ∣ a := by
  unfold root
  rw [Complex.exp_eq_one_iff]
  have hNc : (↑N : ℂ) ≠ 0 := cast_ne_zero.mpr hN.ne'
  have hpi : (2 * ↑rp * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h1 : 2 * ↑rp * I * (↑a : ℂ) = 2 * ↑rp * I * ((↑N : ℂ) * (↑m : ℂ)) := by
      have := (div_eq_iff hNc).mp hm; linear_combination this
    have h2 : (↑a : ℂ) = ↑((N : ℤ) * m) := by push_cast; exact mul_left_cancel₀ hpi h1
    exact_mod_cast h2
  · rintro ⟨m, rfl⟩
    exact ⟨m, by push_cast; field_simp⟩

private lemma root_eq_iff {N : ℕ} (hN : 0 < N) (a b : ℤ) :
    root N a = root N b ↔ (N : ℤ) ∣ a - b := by
  rw [← div_eq_one_iff_eq (root_ne_zero N b), ← root_sub, root_eq_one_iff hN]

private lemma root_congr_mod {N : ℕ} (hN : 0 < N) {a b : ℤ} (h : a % (N : ℤ) = b % (N : ℤ)) :
    root N a = root N b := by
  rw [root_eq_iff hN]; exact Int.ModEq.dvd (Int.ModEq.symm h)

private lemma root_mul_left {c : ℕ} (hc : c ≠ 0) (N : ℕ) (a : ℤ) :
    root (c * N) ((c : ℤ) * a) = root N a := by
  unfold root
  have hcc : (↑c : ℂ) ≠ 0 := cast_ne_zero.mpr hc
  congr 1; push_cast; field_simp

private lemma root_mul_right {c : ℕ} (hc : c ≠ 0) (N : ℕ) (a : ℤ) :
    root (N * c) (a * (c : ℤ)) = root N a := by
  rw [mul_comm N c, mul_comm a (c : ℤ)]; exact root_mul_left hc N a

private lemma root_half {M : ℕ} (hM : 0 < M) : root (2 * M) (M : ℤ) = -1 := by
  have h : root (2 * M) (M : ℤ) = root 2 1 := by simpa [mul_comm] using root_mul_left hM.ne' 2 1
  rw [h]; unfold root
  have heq : 2 * ↑rp * I * (↑(1 : ℤ) : ℂ) / (↑(2 : ℕ) : ℂ) = ↑rp * I := by push_cast; ring1
  rw [heq, Complex.exp_pi_mul_I]

private lemma root_add_half {M : ℕ} (hM : 0 < M) (a : ℤ) :
    root (2 * M) (a + (M : ℤ)) = -root (2 * M) a := by
  rw [root_add, root_half hM, mul_neg_one]

private lemma root_quarter : root 4 1 = I := by
  unfold root
  have h : 2 * ↑rp * I * (↑(1 : ℤ) : ℂ) / (↑(4 : ℕ) : ℂ) = ↑(rp / 2) * I := by push_cast; ring1
  rw [h, Complex.exp_mul_I]
  simp

private lemma root_add_zero_iff {M : ℕ} (hM : 0 < M) (a b : ℤ) :
    root (2 * M) a + root (2 * M) b = 0 ↔ (2 * (M : ℤ)) ∣ a - b - (M : ℤ) := by
  have h1 : root (2 * M) a + root (2 * M) b = 0 ↔ root (2 * M) a = root (2 * M) (b + (M : ℤ)) := by
    rw [root_add_half hM]
    exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [h1, root_eq_iff (by omega), Nat.cast_mul, cast_ofNat,
    show a - (b + (M : ℤ)) = a - b - (M : ℤ) by ring1]

private lemma root_isPrimitive {N : ℕ} (hN : 0 < N) : IsPrimitiveRoot (root N 1) N := by
  have h : root N 1 = exp (2 * ↑rp * I / (↑N : ℂ)) := by
    unfold root; congr 1; push_cast; ring1
  rw [h]; exact Complex.isPrimitiveRoot_exp N hN.ne'

private lemma prime_root_sum {p : ℕ} (hp : p.Prime) :
    ∑ t ∈ range p, root p (t : ℤ) = 0 := by
  have hgs : (∑ t ∈ range p, (root p 1) ^ t) * (root p 1 - 1) = (root p 1) ^ p - 1 :=
    geom_sum_mul (root p 1) p
  rw [root_pow_self hp.ne_zero, sub_self] at hgs
  have hne : root p 1 - 1 ≠ 0 := fun heq => by
    have h1 := (root_eq_one_iff hp.pos 1).mp (sub_eq_zero.mp heq)
    have := Int.le_of_dvd one_pos h1; have := hp.two_le; omega
  rw [← (mul_eq_zero.mp hgs).resolve_right hne]
  exact sum_congr rfl fun t _ => by rw [root_pow, one_mul]

private lemma eq_root_of_pow_eq_one {z : ℂ} {N : ℕ} (hN : 0 < N) (hz : z ^ N = 1) :
    ∃ k ∈ range N, z = root N (k : ℤ) := by
  have hpr := root_isPrimitive hN
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨k, hk, heq⟩ := hpr.eq_pow_of_pow_eq_one hz
  exact ⟨k, mem_range.mpr hk, by rw [← heq, root_pow, one_mul]⟩

private lemma galois_conj_aeval {N : ℕ} (hN : 0 < N) (P : Polynomial ℚ)
    (hP : aeval (root N 1) P = 0) {K : ℕ} (hK : Coprime K N) :
    aeval ((root N 1) ^ K) P = 0 := by
  have hpr : IsPrimitiveRoot (root N 1) N := root_isPrimitive hN
  have hmin : minpoly ℚ (root N 1) = cyclotomic N ℚ :=
    (Polynomial.cyclotomic_eq_minpoly_rat hpr hN).symm
  have hdvd : cyclotomic N ℚ ∣ P := by rw [← hmin]; exact minpoly.dvd ℚ (root N 1) hP
  obtain ⟨Q, rfl⟩ := hdvd
  rw [map_mul]
  have hprK : IsPrimitiveRoot ((root N 1) ^ K) N := hpr.pow_of_coprime K hK
  have h0 : aeval ((root N 1) ^ K) (cyclotomic N ℚ) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact hprK.isRoot_cyclotomic hN
  rw [h0, zero_mul]

private lemma crt_coprime_lift {A M k : ℕ} (hcop : Coprime A M) (hk : Coprime k A) :
    ∃ K : ℕ, K ≡ k [MOD A] ∧ K ≡ 1 [MOD M] ∧ Coprime K (A * M) := by
  let crt := Nat.chineseRemainder hcop k 1
  refine ⟨crt.val, crt.property.1, crt.property.2, Nat.coprime_mul_iff_right.mpr ⟨?_, ?_⟩⟩
  · rw [Coprime, Nat.ModEq.gcd_eq crt.property.1]; exact hk.gcd_eq_one
  · rw [Coprime, Nat.ModEq.gcd_eq crt.property.2]; exact (Nat.coprime_one_left M).gcd_eq_one

private lemma prime_pow_fiber_const {ι : Type*} (S : Finset ι) {p a M : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) (hM : 0 < M) (hcop : Coprime p M) (r b : ι → ℤ)
    (hsum : ∑ i ∈ S, root (p ^ a) (r i) * root M (b i) = 0) :
    ∀ r₀ t : ℤ, (∑ i ∈ S with (p ^ a : ℤ) ∣ r i - (r₀ + t * (p ^ (a - 1) : ℤ)), root M (b i)) =
      ∑ i ∈ S with (p ^ a : ℤ) ∣ r i - r₀, root M (b i) := by
  set A := p ^ a
  set B := p ^ (a - 1)
  have hAB : A = B * p := by dsimp [A, B]; rw [← pow_succ]; congr 1; omega
  have hB : 0 < B := pow_pos hp.pos _
  have hA : 0 < A := pow_pos hp.pos _
  let fib : ℤ → ℂ := fun z => ∑ i ∈ S with (A : ℤ) ∣ r i - z, root M (b i)
  have hfib_congr : ∀ x y : ℤ, (A : ℤ) ∣ x - y → fib x = fib y := fun x y hxy =>
    sum_congr (by
      ext i; simp only [mem_filter]
      exact and_congr_right fun _ =>
        ⟨fun h => by simpa using dvd_add h hxy, fun h => by simpa using dvd_sub h hxy⟩)
      fun _ _ => rfl
  let cPoly : ℕ → Polynomial ℚ := fun j =>
    ∑ i ∈ S with (A : ℤ) ∣ r i - (j : ℤ), X ^ (b i % (M : ℤ)).toNat
  have hcPoly : ∀ j, aeval (root M 1) (cPoly j) = fib j := fun j => by
    simp only [cPoly, fib, map_sum, map_pow, aeval_X]
    refine sum_congr rfl fun i _ => ?_
    rw [root_pow, one_mul]; refine (root_congr_mod hM ?_).symm
    rw [toNat_of_nonneg (emod_nonneg _ (by positivity)), Int.emod_emod]
  have hfib_sum : ∑ j ∈ range A, fib j * (root A 1) ^ j = 0 := by
    simp only [fib, sum_mul, sum_filter, ite_mul, zero_mul]
    rw [sum_comm]; refine (sum_congr rfl fun i _ => ?_).trans hsum
    set j0 := (r i % (A : ℤ)).toNat
    have hjc : (j0 : ℤ) = r i % (A : ℤ) := toNat_of_nonneg (emod_nonneg _ (by positivity))
    have hlt : r i % (A : ℤ) < (A : ℤ) := emod_lt_of_pos _ (by positivity)
    have hd0 : (A : ℤ) ∣ r i - j0 :=
      ⟨r i / A, by rw [hjc]; linarith [emod_add_mul_ediv (r i) (A : ℤ)]⟩
    rw [sum_eq_single j0]
    · rw [if_pos hd0, root_pow, one_mul, mul_comm, (root_eq_iff hA _ _).mpr hd0]
    · intro j hj hne; refine if_neg fun hd => hne ?_
      have hjlt := mem_range.mp hj
      have := Int.eq_zero_of_abs_lt_dvd (by simpa using dvd_sub hd hd0 : (A : ℤ) ∣ j0 - j)
        (abs_lt.mpr ⟨by omega, by omega⟩)
      omega
    · exact fun h => absurd (mem_range.mpr (by omega)) h
  have hgal : ∀ k : ℕ, Coprime k A →
      ∑ j ∈ range A, fib j * ((root A 1) ^ k) ^ j = 0 := fun k hk => by
    let P : Polynomial ℚ := ∑ j ∈ range A, (cPoly j).comp (X ^ A) * X ^ (M * j)
    have hev : ∀ u : ℕ, aeval ((root (A * M) 1) ^ u) P =
        ∑ j ∈ range A, aeval ((root M 1) ^ u) (cPoly j) * ((root A 1) ^ u) ^ j := fun u => by
      have hA1 : ((root (A * M) 1) ^ u) ^ A = (root M 1) ^ u := by
        rw [← pow_mul, mul_comm u, pow_mul, root_pow, one_mul]
        congr 1; simpa using root_mul_left hA.ne' M 1
      have hM1 : ∀ j, ((root (A * M) 1) ^ u) ^ (M * j) = ((root A 1) ^ u) ^ j := fun j => by
        rw [← pow_mul, show u * (M * j) = M * (u * j) by ring1, pow_mul, root_pow, one_mul,
          mul_comm A M, show root (M * A) (M : ℤ) = root A 1 by
            simpa using root_mul_left hM.ne' A 1, pow_mul]
      simp only [P, map_sum, map_mul, Polynomial.aeval_comp, map_pow, aeval_X, hA1, hM1]
    have hP0 : aeval (root (A * M) 1) P = 0 := by
      have h1 := hev 1; simp only [pow_one, hcPoly] at h1; exact h1.trans hfib_sum
    obtain ⟨u, huA, huM, hucop⟩ := crt_coprime_lift (hcop.pow_left a) hk
    have hu0 := galois_conj_aeval (Nat.mul_pos hA hM) P hP0 hucop
    rw [hev u] at hu0
    have hMu : (root M 1) ^ u = root M 1 := by
      rw [root_pow, one_mul]; exact root_congr_mod hM (by exact_mod_cast huM)
    have hAu : (root A 1) ^ u = (root A 1) ^ k := by
      rw [root_pow, root_pow, one_mul, one_mul]; exact root_congr_mod hA (by exact_mod_cast huA)
    simpa only [hMu, hAu, hcPoly] using hu0
  have hdvdF : cyclotomic A ℂ ∣ ∑ j ∈ range A, C (fib j) * X ^ j := by
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots (root_isPrimitive hA)]
    refine prod_dvd_of_coprime
      (fun z _ w _ hne => Polynomial.pairwise_coprime_X_sub_C (fun x y : ℂ => id) hne)
      fun z hz => Polynomial.dvd_iff_isRoot.mpr ?_
    rw [mem_primitiveRoots hA] at hz
    obtain ⟨k, _, rfl⟩ := eq_root_of_pow_eq_one hA hz.pow_eq_one
    rw [← one_mul (k : ℤ), ← root_pow] at hz ⊢
    have hk : Coprime k A := ((root_isPrimitive hA).pow_iff_coprime hA k).mp hz
    simpa [IsRoot, Polynomial.eval_finsetSum] using hgal k hk
  set R : Polynomial ℂ := ∑ j ∈ range (B * (p - 1)),
    C (fib j - fib ((j % B + B * (p - 1) : ℕ) : ℤ)) * X ^ j
  have hPhi : cyclotomic A ℂ = ∑ s ∈ range p, X ^ (B * s) := by
    have h1 := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℂ) (n := a - 1) hp
    rw [show a - 1 + 1 = a by omega] at h1
    simpa only [A, B, pow_mul] using h1
  have hquot : (∑ j ∈ range A, C (fib j) * X ^ j) - R =
      (∑ r ∈ range B, C (fib ((r + B * (p - 1) : ℕ) : ℤ)) * X ^ r) * cyclotomic A ℂ := by
    ext n
    simp only [R, hPhi, Polynomial.coeff_sub, sum_mul, mul_sum, mul_assoc, ← pow_add,
      finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hn : n < A
    · have hnr : n % B < B := mod_lt n hB
      have hnq : n / B < p := div_lt_of_lt_mul (by rwa [← hAB])
      have hnd : n = n % B + B * (n / B) := (mod_add_div n B).symm
      have hrhs : (∑ s ∈ range p, ∑ x ∈ range B,
          if n = x + B * s then fib ((x + B * (p - 1) : ℕ) : ℤ) else 0) =
          fib ((n % B + B * (p - 1) : ℕ) : ℤ) := by
        rw [sum_eq_single (n / B), sum_eq_single (n % B)]
        · simp [← hnd]
        · intro x _ hne; exact if_neg fun h => hne (by linarith)
        · exact fun h => absurd (mem_range.mpr hnr) h
        · intro s _ hne; refine sum_eq_zero fun x hx => if_neg fun h => hne ?_
          have := mem_range.mp hx
          rw [h, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt this, zero_add]
        · exact fun h => absurd (mem_range.mpr hnq) h
      rw [hrhs, sum_ite_eq (range A), if_pos (mem_range.mpr hn), sum_ite_eq (range (B * (p - 1)))]
      by_cases hlt : n < B * (p - 1)
      · rw [if_pos (mem_range.mpr hlt)]; ring1
      · rw [if_neg (by simpa using hlt)]
        have hqp : n / B = p - 1 := by
          by_contra hne
          have := Nat.mul_le_mul_left B (show n / B + 1 ≤ p - 1 by omega)
          rw [Nat.mul_add, mul_one] at this; omega
        rw [sub_zero]; congr 2; rw [← hqp]; exact hnd
    · have hn2 : ¬ n < B * (p - 1) := fun h => hn (lt_of_lt_of_le h (by rw [hAB]; gcongr; omega))
      rw [sum_ite_eq, if_neg (by simpa using hn), sum_ite_eq, if_neg (by simpa using hn2), sub_zero]
      refine (sum_eq_zero fun s hs => sum_eq_zero fun x hx => if_neg fun h => hn ?_).symm
      have := mem_range.mp hx
      have := Nat.mul_le_mul_left B (show s + 1 ≤ p from mem_range.mp hs)
      rw [h, hAB, Nat.mul_add, mul_one] at *; omega
  have hdvdR : cyclotomic A ℂ ∣ R := by
    have := dvd_sub hdvdF ⟨_, hquot.trans (mul_comm _ _)⟩
    rwa [sub_sub_cancel] at this
  have hR0 : R = 0 := by
    by_contra hne
    have hdeg := Polynomial.natDegree_le_of_dvd hdvdR hne
    rw [Polynomial.natDegree_cyclotomic, show A.totient = B * (p - 1) by
      simpa [A, B, mul_comm] using Nat.totient_prime_pow hp (by omega : 0 < a)] at hdeg
    have hpos : 0 < B * (p - 1) := Nat.mul_pos hB (by have := hp.two_le; omega)
    have hlt : R.natDegree < B * (p - 1) :=
      lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ((Finset.sup_lt_iff hpos).mpr fun j hj =>
        lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) (mem_range.mp hj))
    omega
  have hcell : ∀ r < B, ∀ s < p, fib ((r + B * s : ℕ) : ℤ) = fib ((r + B * (p - 1) : ℕ) : ℤ) :=
    fun r hr s hs => by
      by_cases hsp : s = p - 1
      · rw [hsp]
      · have hlt : r + B * s < B * (p - 1) := by
          have := Nat.mul_le_mul_left B (show s + 1 ≤ p - 1 by omega); linarith
        have hc := congr_arg (fun Q => Polynomial.coeff Q (r + B * s)) hR0
        simp only [R, Polynomial.coeff_zero, finsetSum_coeff, coeff_C_mul, coeff_X_pow,
          mul_ite, mul_one, mul_zero, sum_ite_eq, if_pos (mem_range.mpr hlt),
          add_mul_mod_self_left, mod_eq_of_lt hr] at hc
        exact sub_eq_zero.mp hc
  intro r₀ t
  have hBz : (0 : ℤ) < B := Nat.cast_pos.mpr hB
  have hpz : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
  set r₁ := (r₀ % (B : ℤ)).toNat
  have hr₁c : (r₁ : ℤ) = r₀ % B := toNat_of_nonneg (emod_nonneg _ hBz.ne')
  have hr₁lt : r₁ < B := by have := emod_lt_of_pos r₀ hBz; omega
  have hred : ∀ z : ℤ, z % B = r₁ → fib z = fib ((r₁ + B * (p - 1) : ℕ) : ℤ) := fun z hz => by
    set s := ((z / (B : ℤ)) % (p : ℤ)).toNat
    have hsc : (s : ℤ) = (z / B) % p := toNat_of_nonneg (emod_nonneg _ hpz.ne')
    have hslt : s < p := by have := emod_lt_of_pos (z / (B : ℤ)) hpz; omega
    refine (hfib_congr z ((r₁ + B * s : ℕ) : ℤ) ?_).trans (hcell r₁ hr₁lt s hslt)
    refine ⟨(z / B) / p, ?_⟩
    have h1 := emod_add_mul_ediv z (B : ℤ)
    have h2 := emod_add_mul_ediv (z / (B : ℤ)) (p : ℤ)
    rw [hz, ← h2, ← hsc] at h1; push_cast [hAB]; linear_combination -h1
  exact (hred _ (by
    change (r₀ + t * (B : ℤ)) % (B : ℤ) = r₁
    rw [add_mul_emod_self_right, hr₁c])).trans (hred r₀ hr₁c.symm).symm

private lemma bezout_root_split {A M : ℕ} (hA : 0 < A) (hM : 0 < M) (hcop : Coprime A M) :
    ∃ u v : ℤ, u * (M : ℤ) + v * (A : ℤ) = 1 ∧
      ∀ e : ℤ, root (A * M) e = root A (u * e) * root M (v * e) := by
  have hgcd : ((Nat.gcd A M : ℕ) : ℤ) = (A : ℤ) * Nat.gcdA A M + (M : ℤ) * Nat.gcdB A M :=
    Nat.gcd_eq_gcd_ab A M
  rw [hcop.gcd_eq_one, cast_one] at hgcd
  refine ⟨Nat.gcdB A M, Nat.gcdA A M, by linarith, fun e => ?_⟩
  rw [← root_mul_right hM.ne' A (Nat.gcdB A M * e),
    ← root_mul_left hA.ne' M (Nat.gcdA A M * e), ← root_add]
  congr 1; linear_combination e * hgcd

private lemma unit_conj_eq_inv {z : ℂ} (hz : ‖z‖ = 1) : cJ z = z⁻¹ := by
  have h : (‖z‖ : ℂ) ^ 2 = cJ z * z := by
    rw [mul_comm, mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [hz, Complex.ofReal_one, one_pow] at h
  exact eq_inv_of_mul_eq_one_left h.symm

private lemma unit_eq_pm_one_of_conj {w : ℂ} (hw : ‖w‖ = 1) (hc : cJ w = w) :
    w = 1 ∨ w = -1 := by
  have him : w.im = 0 := by
    have := congr_arg Complex.im hc; simp only [Complex.conj_im] at this; linarith
  have hre : w.re ^ 2 = 1 := by
    have := Complex.sq_norm w; rw [hw, one_pow, normSq_apply, him] at this; linarith
  rcases sq_eq_one_iff.mp hre with h | h
  · exact Or.inl (Complex.ext (by simp [h]) (by simp [him]))
  · exact Or.inr (Complex.ext (by simp [h]) (by simp [him]))

private lemma unit_add_eq_unit {u₁ u₂ w : ℂ}
    (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) (hw : ‖w‖ = 1) (h : u₁ + u₂ = w) :
    (u₁ = w * root 6 1 ∧ u₂ = w * root 6 (-1)) ∨
    (u₁ = w * root 6 (-1) ∧ u₂ = w * root 6 1) := by
  have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hw
  set a : ℂ := u₁ / w
  set b : ℂ := u₂ / w
  have ha : ‖a‖ = 1 := by simp [a, h₁, hw]
  have hb : ‖b‖ = 1 := by simp [b, h₂, hw]
  have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, h, div_self hw0]
  have ha0 : a ≠ 0 := fun h0 => by simp [h0] at ha
  have hb0 : b ≠ 0 := fun h0 => by simp [h0] at hb
  have hinv : a⁻¹ + b⁻¹ = 1 := by rw [← unit_conj_eq_inv ha, ← unit_conj_eq_inv hb, ← map_add, hab,
    map_one]
  have hab1 : a * b = 1 := by
    have : (a + b) / (a * b) = 1 := by
      rw [add_div, div_mul_cancel_left₀ ha0, div_mul_cancel_right₀ hb0, add_comm]; exact hinv
    rw [hab, div_eq_one_iff_eq (mul_ne_zero ha0 hb0)] at this; exact this.symm
  have haq : a ^ 2 - a + 1 = 0 := by
    have hb' : b = 1 - a := by linear_combination hab
    rw [hb'] at hab1; linear_combination -hab1
  set ζ : ℂ := root 6 1
  have hζ3 : ζ ^ 3 = -1 := by
    dsimp [ζ]; rw [root_pow, one_mul]; exact root_half (by norm_num : 0 < 3)
  have hζ_ne : ζ ≠ -1 := fun heq => by
    have h13 : root 6 1 = root 6 3 := heq.trans (root_half (by norm_num : 0 < 3)).symm
    rw [root_eq_iff (by norm_num)] at h13; omega
  have hζq : ζ ^ 2 - ζ + 1 = 0 := by
    have h0 : (ζ + 1) * (ζ ^ 2 - ζ + 1) = 0 := by
      calc (ζ + 1) * (ζ ^ 2 - ζ + 1) = ζ ^ 3 + 1 := by ring1
        _ = 0 := by rw [hζ3]; ring1
    exact (mul_eq_zero.mp h0).resolve_left fun h1 => hζ_ne (by linear_combination h1)
  have hζi : root 6 (-1) = 1 - ζ := by
    rw [root_neg]; exact inv_eq_of_mul_eq_one_right (by linear_combination -hζq)
  have hfac : (a - ζ) * (a - (1 - ζ)) = 0 := by linear_combination haq - hζq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left
    have ha' : a = ζ := sub_eq_zero.mp h1
    have hb' : b = root 6 (-1) := by rw [hζi, ← ha']; linear_combination hab
    exact ⟨by rw [← ha']; exact (mul_div_cancel₀ u₁ hw0).symm,
      by rw [← hb']; exact (mul_div_cancel₀ u₂ hw0).symm⟩
  · right
    have ha' : a = 1 - ζ := sub_eq_zero.mp h2
    have hb' : b = ζ := by linear_combination hab - ha'
    exact ⟨by rw [hζi, ← ha']; exact (mul_div_cancel₀ u₁ hw0).symm,
      by rw [← hb']; exact (mul_div_cancel₀ u₂ hw0).symm⟩

private lemma unit_three_sum_zero {u₁ u₂ u₃ : ℂ}
    (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) (h₃ : ‖u₃‖ = 1) (h : u₁ + u₂ + u₃ = 0) :
    (u₂ = u₁ * root 3 1 ∧ u₃ = u₁ * root 3 2) ∨
    (u₂ = u₁ * root 3 2 ∧ u₃ = u₁ * root 3 1) := by
  have heq : u₂ + u₃ = -u₁ := by linear_combination h
  have hnm : ‖-u₁‖ = 1 := by rw [norm_neg, h₁]
  have hr1 : -root 6 1 = root 3 2 := by
    rw [← root_add_half (by norm_num : 0 < 3) 1]
    simpa using root_mul_left (by norm_num : (2 : ℕ) ≠ 0) 3 2
  have hr2 : -root 6 (-1) = root 3 1 := by
    rw [← root_add_half (by norm_num : 0 < 3) (-1)]
    simpa using root_mul_left (by norm_num : (2 : ℕ) ≠ 0) 3 1
  rcases unit_add_eq_unit h₂ h₃ hnm heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inr ⟨by rw [ha, neg_mul, ← mul_neg, hr1], by rw [hb, neg_mul, ← mul_neg, hr2]⟩
  · exact Or.inl ⟨by rw [ha, neg_mul, ← mul_neg, hr2], by rw [hb, neg_mul, ← mul_neg, hr1]⟩

private lemma unit_four_sum_zero {u₁ u₂ u₃ u₄ : ℂ}
    (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) (h₃ : ‖u₃‖ = 1) (h₄ : ‖u₄‖ = 1)
    (h : u₁ + u₂ + u₃ + u₄ = 0) :
    u₁ + u₂ = 0 ∨ u₁ + u₃ = 0 ∨ u₁ + u₄ = 0 := by
  have h10 : u₁ ≠ 0 := fun h0 => by simp [h0] at h₁
  have h20 : u₂ ≠ 0 := fun h0 => by simp [h0] at h₂
  have h30 : u₃ ≠ 0 := fun h0 => by simp [h0] at h₃
  have h40 : u₄ ≠ 0 := fun h0 => by simp [h0] at h₄
  have hinv : u₁⁻¹ + u₂⁻¹ + u₃⁻¹ + u₄⁻¹ = 0 := by
    rw [← unit_conj_eq_inv h₁, ← unit_conj_eq_inv h₂, ← unit_conj_eq_inv h₃,
      ← unit_conj_eq_inv h₄, ← map_add, ← map_add, ← map_add, h, map_zero]
  have hsym : u₂ * u₃ * u₄ + u₁ * u₃ * u₄ + u₁ * u₂ * u₄ + u₁ * u₂ * u₃ = 0 := by
    have h0 := congr_arg (fun z => z * (u₁ * u₂ * u₃ * u₄)) hinv
    simp only [zero_mul, add_mul] at h0
    have t1 : u₁⁻¹ * (u₁ * u₂ * u₃ * u₄) = u₂ * u₃ * u₄ := by field_simp
    have t2 : u₂⁻¹ * (u₁ * u₂ * u₃ * u₄) = u₁ * u₃ * u₄ := by field_simp
    have t3 : u₃⁻¹ * (u₁ * u₂ * u₃ * u₄) = u₁ * u₂ * u₄ := by field_simp
    have t4 : u₄⁻¹ * (u₁ * u₂ * u₃ * u₄) = u₁ * u₂ * u₃ := by field_simp
    rwa [t1, t2, t3, t4] at h0
  have hfac : (u₁ + u₂) * (u₁ + u₃) * (u₁ + u₄) = 0 := by
    have hu4 : u₄ = -(u₁ + u₂ + u₃) := by linear_combination h
    rw [hu4] at hsym ⊢; linear_combination hsym
  rcases mul_eq_zero.mp hfac with h123 | h14
  · exact (mul_eq_zero.mp h123).elim Or.inl (fun h13 => Or.inr (Or.inl h13))
  · exact Or.inr (Or.inr h14)

private def PairFree {ι : Type*} (u : ι → ℂ) (I : Finset ι) : Prop :=
  ∀ p ∈ I, ∀ q ∈ I, u p + u q ≠ 0

private lemma pairFree_card_ne {ι : Type*} {u : ι → ℂ} {R : Finset ι}
    (hu : ∀ p ∈ R, ‖u p‖ = 1) (hpf : PairFree u R) (hsum : ∑ p ∈ R, u p = 0) :
    R.card ≠ 1 ∧ R.card ≠ 2 ∧ R.card ≠ 4 := by
  classical
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun h4 => ?_⟩
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
    have := hu a (mem_singleton_self a); simp_all
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
    rw [sum_pair hab] at hsum; exact hpf a (by simp) b (by simp) hsum
  · obtain ⟨a, S3, ha, rfl, h3⟩ := card_eq_succ.mp h4
    obtain ⟨b, S2, hb, rfl, h2⟩ := card_eq_succ.mp h3
    obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.mp h2
    simp only [sum_insert ha, sum_insert hb, sum_pair hcd] at hsum
    have h4' : u a + u b + u c + u d = 0 := by linear_combination hsum
    rcases unit_four_sum_zero (hu a (by simp)) (hu b (by simp))
      (hu c (by simp)) (hu d (by simp)) h4' with hab | hac | had
    · exact hpf a (by simp) b (by simp) hab
    · exact hpf a (by simp) c (by simp) hac
    · exact hpf a (by simp) d (by simp) had

private def HasThreeCycle {ι : Type*} (u : ι → ℂ) (I : Finset ι) : Prop :=
  I.card = 6 ∧ ∃ T ⊆ I, T.card = 3 ∧ ∑ p ∈ T, u p = 0

private lemma prime_five : Nat.Prime 5 := by
  rw [Nat.prime_def_lt']; refine ⟨by norm_num, fun d hd2 hd5 => ?_⟩; interval_cases d <;> omega

private lemma prime_seven : Nat.Prime 7 := by
  rw [Nat.prime_def_lt']; refine ⟨by norm_num, fun d hd2 hd7 => ?_⟩; interval_cases d <;> omega

private lemma not_prime_of_dvd {n d : ℕ} (hd : d ∣ n) (h1 : d ≠ 1) (hn : d ≠ n) : ¬ n.Prime :=
  fun hp => (hp.eq_one_or_self_of_dvd d hd).elim h1 hn

private lemma fpf_involution_even_card {ι : Type*} (S : Finset ι) (τ : ι → ι)
    (hclosed : ∀ p ∈ S, τ p ∈ S) (hinv : ∀ p ∈ S, τ (τ p) = p) (hfpf : ∀ p ∈ S, τ p ≠ p) :
    S.card % 2 = 0 := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · subst hn; rfl
    · have hq : τ p ∈ S.erase p := mem_erase.mpr ⟨hfpf p hp, hclosed p hp⟩
      let S' := (S.erase p).erase (τ p)
      have hc : S'.card + 2 = k := by
        have h1 := card_erase_of_mem hq
        have h2 := card_erase_of_mem hp
        have : 1 ≤ S.card := card_pos.mpr ⟨p, hp⟩
        have : 1 ≤ (S.erase p).card := card_pos.mpr ⟨τ p, hq⟩
        dsimp [S']; omega
      have hcl' : ∀ x ∈ S', τ x ∈ S' := fun x hx => by
        have hx1 := mem_erase.mp hx
        have hx2 := mem_erase.mp hx1.2
        refine mem_erase.mpr ⟨fun he => hx2.1 ?_, mem_erase.mpr ⟨fun he => hx1.1 ?_,
          hclosed x hx2.2⟩⟩
        · rw [← hinv x hx2.2, he, hinv p hp]
        · rw [← hinv x hx2.2, he]
      have hsub : S' ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
      have hmod := ih S'.card (by omega) S' hcl' (fun x hx => hinv x (hsub hx))
        (fun x hx => hfpf x (hsub hx)) rfl
      omega

private lemma conj_disjoint_subsum {ι : Type*} {u : ι → ℂ} {I T : Finset ι}
    {τ : ι → ι} (hu : ∀ p ∈ I, ‖u p‖ = 1) (hpf : PairFree u I)
    (hsz : I.card = 6 ∨ I.card = 8) (hsum : ∑ p ∈ I, u p = 0)
    (hτm : ∀ p ∈ I, τ p ∈ I) (hτi : ∀ p ∈ I, τ (τ p) = p)
    (hτc : ∀ p ∈ I, u (τ p) = cJ (u p))
    (hsub : T ⊆ I) (hne : T.Nonempty) (hdis : ∀ p ∈ T, τ p ∉ T) (hT : ∑ p ∈ T, u p = 0) :
    HasThreeCycle u I := by
  classical
  have hpfT : PairFree u T := fun p hp q hq => hpf p (hsub hp) q (hsub hq)
  have huT : ∀ p ∈ T, ‖u p‖ = 1 := fun p hp => hu p (hsub hp)
  have ⟨hn1, hn2, hn4⟩ := pairFree_card_ne huT hpfT hT
  have hinj : Set.InjOn τ (T : Set ι) := fun x hx y hy hxy => by
    rw [← hτi x (hsub hx), hxy, hτi y (hsub hy)]
  have hT'sub : T.image τ ⊆ I := image_subset_iff.mpr fun p hp => hτm p (hsub hp)
  have hT'dis : Disjoint T (T.image τ) := disjoint_right.mpr fun y hy hyT => by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact hdis x hx hyT
  have hcard2 : (T ∪ T.image τ).card = 2 * T.card := by
    rw [card_union_of_disjoint hT'dis, card_image_of_injOn hinj]; ring1
  have hle : 2 * T.card ≤ I.card := hcard2 ▸ card_le_card (union_subset hsub hT'sub)
  have hpos : 1 ≤ T.card := card_pos.mpr hne
  have hTc : T.card = 3 := by omega
  rcases hsz with h6 | h8
  · exact ⟨h6, T, hsub, hTc, hT⟩
  · exfalso
    have hT'sum : ∑ p ∈ T.image τ, u p = 0 := by
      rw [sum_image hinj]
      calc ∑ p ∈ T, u (τ p) = ∑ p ∈ T, cJ (u p) := sum_congr rfl fun p hp => hτc p (hsub hp)
        _ = cJ (∑ p ∈ T, u p) := (map_sum cJ u T).symm
        _ = 0 := by rw [hT, map_zero]
    set R := I \ (T ∪ T.image τ)
    have hRsub : R ⊆ I := sdiff_subset
    have hRc : R.card = 2 := by
      rw [card_sdiff_of_subset (union_subset hsub hT'sub), h8, hcard2, hTc]
    have hRsum : ∑ p ∈ R, u p = 0 := by
      have := sum_sdiff (union_subset hsub hT'sub) (f := u)
      rw [sum_union hT'dis, hT, hT'sum, hsum, add_zero, add_zero] at this
      exact this
    exact (pairFree_card_ne (fun p hp => hu p (hRsub hp))
      (fun p hp q hq => hpf p (hRsub hp) q (hRsub hq)) hRsum).2.1 hRc

private lemma extract_prime_pow {L p : ℕ} (hL : 0 < L) (hp : p.Prime) (hd : p ∣ L) :
    ∃ a M : ℕ, 1 ≤ a ∧ 0 < M ∧ L = p ^ a * M ∧ ¬ p ∣ M := by
  induction L using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨k, rfl⟩ := hd
    have hp2 := hp.two_le
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at hL
      · exact hk
    by_cases hpk : p ∣ k
    · obtain ⟨a, M, ha, hM, hkM, hnd⟩ := ih k (lt_mul_of_one_lt_left hk (by omega)) hk hpk
      exact ⟨a + 1, M, by omega, hM, by rw [hkM, pow_succ', mul_assoc], hnd⟩
    · exact ⟨1, k, le_rfl, hk, by rw [pow_one], hpk⟩

private lemma pairFree_prime_pow_elim {ι : Type*} {I : Finset ι} {τ : ι → ι}
    {L : ℕ} {r : ι → ℤ} (hL : 0 < L)
    (hpf : PairFree (fun i => root L (r i)) I)
    (hsz : I.card = 6 ∨ I.card = 8)
    (hsum : ∑ i ∈ I, root L (r i) = 0)
    (hτm : ∀ i ∈ I, τ i ∈ I) (hτi : ∀ i ∈ I, τ (τ i) = i)
    (hτr : ∀ i ∈ I, r (τ i) = -r i)
    (hntc : ¬ HasThreeCycle (fun i => root L (r i)) I)
    {p : ℕ} (hp : p.Prime) (hpL : p ∣ L) (hess : ∃ i₀ ∈ I, ¬ (p : ℤ) ∣ r i₀) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  classical
  obtain ⟨a, M, ha, hM, hLM, hnd⟩ := extract_prime_pow hL hp hpL
  have hcop : Coprime p M := hp.coprime_iff_not_dvd.mpr hnd
  have hA : 0 < p ^ a := pow_pos hp.pos a
  obtain ⟨u₀, v₀, huv, hsplit⟩ := bezout_root_split hA hM (hcop.pow_left a)
  let u : ι → ℂ := fun i => root L (r i)
  have hu : ∀ i ∈ I, ‖u i‖ = 1 := fun i _ => root_norm L (r i)
  have hτc : ∀ i ∈ I, u (τ i) = cJ (u i) := fun i hi => by dsimp [u]; rw [hτr i hi, root_conj]
  have hsum' : ∑ i ∈ I, root (p ^ a) (u₀ * r i) * root M (v₀ * r i) = 0 := by
    rw [← hsum]; exact sum_congr rfl fun i _ => by rw [hLM, hsplit]
  have hfib := prime_pow_fiber_const I hp ha hM hcop (fun i => u₀ * r i) (fun i => v₀ * r i) hsum'
  obtain ⟨i₀, hi₀, hpr₀⟩ := hess
  by_contra hbig
  have hp11 : 11 ≤ p := by
    have hp2 := hp.two_le
    by_contra hlt; interval_cases p
    · exact hbig (Or.inl rfl)
    · exact hbig (Or.inr (Or.inl rfl))
    · exact not_prime_of_dvd (d := 2) (by omega) (by omega) (by omega) hp
    · exact hbig (Or.inr (Or.inr (Or.inl rfl)))
    · exact not_prime_of_dvd (d := 2) (by omega) (by omega) (by omega) hp
    · exact hbig (Or.inr (Or.inr (Or.inr rfl)))
    · exact not_prime_of_dvd (d := 2) (by omega) (by omega) (by omega) hp
    · exact not_prime_of_dvd (d := 3) (by omega) (by omega) (by omega) hp
    · exact not_prime_of_dvd (d := 2) (by omega) (by omega) (by omega) hp
  have hpu₀ : ¬ (p : ℤ) ∣ u₀ * r i₀ := fun hd => by
    have h1 : (p : ℤ) ∣ u₀ * (M : ℤ) * r i₀ := by
      rw [mul_right_comm]; exact dvd_mul_of_dvd_left hd (M : ℤ)
    have h2 : (p : ℤ) ∣ v₀ * ((p ^ a : ℕ) : ℤ) * r i₀ := by
      have : (p : ℤ) ∣ ((p ^ a : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right this v₀) _
    have h3 := dvd_add h1 h2
    rw [← add_mul, huv, one_mul] at h3; exact hpr₀ h3
  set r₀ := u₀ * r i₀
  let F : ℕ → Finset ι := fun t =>
    I.filter (fun i => ((p ^ a : ℕ) : ℤ) ∣ u₀ * r i - (r₀ + (t : ℤ) * ((p ^ (a - 1) : ℕ) : ℤ)))
  have hF0_ne : (F 0).Nonempty := ⟨i₀, mem_filter.mpr ⟨hi₀, by simp [r₀]⟩⟩
  by_cases hz : (∑ i ∈ F 0, root M (v₀ * r i)) = 0
  · have hTsum : ∑ i ∈ F 0, u i = 0 := by
      calc ∑ i ∈ F 0, u i
          = ∑ i ∈ F 0, root (p ^ a) r₀ * root M (v₀ * r i) :=
            sum_congr rfl fun i hi => by
              have hd := (mem_filter.mp hi).2; simp only [Nat.cast_zero, zero_mul, add_zero] at hd
              dsimp [u]; rw [hLM, hsplit, (root_eq_iff hA _ _).mpr hd]
        _ = root (p ^ a) r₀ * ∑ i ∈ F 0, root M (v₀ * r i) := (mul_sum _ _ _).symm
        _ = 0 := by rw [hz, mul_zero]
    have hdis : ∀ i ∈ F 0, τ i ∉ F 0 := fun i hi hτ => by
      have ⟨hiI, h1⟩ := mem_filter.mp hi
      have h2 := (mem_filter.mp hτ).2
      simp only [Nat.cast_zero, zero_mul, add_zero] at h1 h2
      rw [hτr i hiI, mul_neg] at h2
      have hpA : (p : ℤ) ∣ ((p ^ a : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by omega)
      have hsum2 : (p : ℤ) ∣ 2 * r₀ := by
        have := dvd_trans hpA (dvd_add h1 h2)
        rw [show u₀ * r i - r₀ + (-(u₀ * r i) - r₀) = -(2 * r₀) by ring1, dvd_neg] at this
        exact this
      have hcop2 : IsCoprime (p : ℤ) 2 := Nat.isCoprime_iff_coprime.mpr
        ((prime_two.coprime_iff_not_dvd.mpr fun h2 => by
          rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega).symm)
      exact hpu₀ (hcop2.dvd_of_dvd_mul_left hsum2)
    exact hntc (conj_disjoint_subsum hu hpf hsz hsum hτm hτi hτc
      (filter_subset _ _) hF0_ne hdis hTsum)
  · have hne_t : ∀ t ∈ range p, 1 ≤ (F t).card := fun t _ => card_pos.mpr (by
      by_contra hem
      rw [not_nonempty_iff_eq_empty] at hem
      have := hfib r₀ (t : ℤ)
      have hFt : (I.filter fun i => (p : ℤ) ^ a ∣ u₀ * r i -
          (r₀ + (t : ℤ) * (p : ℤ) ^ (a - 1))) = F t := by ext i; simp [F]
      have hF0 : (I.filter fun i => (p : ℤ) ^ a ∣ u₀ * r i - r₀) = F 0 := by
        ext i; simp only [F, mem_filter, Nat.cast_pow, Nat.cast_zero, zero_mul, add_zero]
      rw [hFt, hF0] at this
      rw [hem, sum_empty] at this; exact hz this.symm)
    have hpw : (range p : Set ℕ).PairwiseDisjoint F := fun s hs t ht hst =>
      disjoint_left.mpr fun i his hit => by
        have h1 := (mem_filter.mp his).2
        have h2 := (mem_filter.mp hit).2
        have hd : ((p ^ a : ℕ) : ℤ) ∣ ((t : ℤ) - (s : ℤ)) * ((p ^ (a - 1) : ℕ) : ℤ) := by
          have h12 := dvd_sub h1 h2
          rwa [show u₀ * r i - (r₀ + (s : ℤ) * ((p ^ (a - 1) : ℕ) : ℤ)) -
            (u₀ * r i - (r₀ + (t : ℤ) * ((p ^ (a - 1) : ℕ) : ℤ))) =
            ((t : ℤ) - (s : ℤ)) * ((p ^ (a - 1) : ℕ) : ℤ) by ring1] at h12
        have hAB : ((p ^ a : ℕ) : ℤ) = (p : ℤ) * ((p ^ (a - 1) : ℕ) : ℤ) := by
          norm_cast; rw [mul_comm, ← pow_succ]; congr 1; omega
        rw [hAB] at hd
        have hB0 : ((p ^ (a - 1) : ℕ) : ℤ) ≠ 0 := by positivity
        have hpd : (p : ℤ) ∣ (t : ℤ) - (s : ℤ) := (mul_dvd_mul_iff_right hB0).mp hd
        have hs' := mem_range.mp hs; have ht' := mem_range.mp ht
        have := Int.eq_zero_of_abs_lt_dvd hpd (abs_lt.mpr ⟨by omega, by omega⟩); omega
    have hcard : p ≤ I.card :=
      calc p = ∑ _t ∈ range p, 1 := by simp
        _ ≤ ∑ t ∈ range p, (F t).card := sum_le_sum hne_t
        _ = ((range p).biUnion F).card := (card_biUnion hpw).symm
        _ ≤ I.card := card_le_card (biUnion_subset.mpr fun t _ => filter_subset _ _)
    omega

private lemma pairFree_higher_pow_elim {ι : Type*} {I : Finset ι} {τ : ι → ι}
    {L : ℕ} {r : ι → ℤ} (hL : 0 < L)
    (hpf : PairFree (fun i => root L (r i)) I)
    (hsz : I.card = 6 ∨ I.card = 8)
    (hsum : ∑ i ∈ I, root L (r i) = 0)
    (hτm : ∀ i ∈ I, τ i ∈ I) (hτi : ∀ i ∈ I, τ (τ i) = i)
    (hτr : ∀ i ∈ I, r (τ i) = -r i)
    (hntc : ¬ HasThreeCycle (fun i => root L (r i)) I)
    {p k : ℕ} (hp : p.Prime) (hk : (p = 2 ∧ k = 3) ∨ (p ≠ 2 ∧ k = 2))
    (hess : ∃ i₀ ∈ I, ¬ (p : ℤ) ∣ r i₀) : ¬ p ^ k ∣ L := fun hpkL => by
  classical
  have hpL : p ∣ L := dvd_trans (dvd_pow_self p (by rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega))
    hpkL
  obtain ⟨a, M, ha, hM, hLM, hnd⟩ := extract_prime_pow hL hp hpL
  have hka : k ≤ a := by
    by_contra hlt
    have hd1 : p ^ (a + 1) ∣ p ^ a * M :=
      hLM ▸ dvd_trans (pow_dvd_pow p (by omega : a + 1 ≤ k)) hpkL
    rw [pow_succ] at hd1
    exact hnd ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp hd1)
  have hcop : Coprime p M := hp.coprime_iff_not_dvd.mpr hnd
  have hA : 0 < p ^ a := pow_pos hp.pos a
  obtain ⟨u₀, v₀, huv, hsplit⟩ := bezout_root_split hA hM (hcop.pow_left a)
  let u : ι → ℂ := fun i => root L (r i)
  have hu : ∀ i ∈ I, ‖u i‖ = 1 := fun i _ => root_norm L (r i)
  have hτc : ∀ i ∈ I, u (τ i) = cJ (u i) := fun i hi => by dsimp [u]; rw [hτr i hi, root_conj]
  have hsum' : ∑ i ∈ I, root (p ^ a) (u₀ * r i) * root M (v₀ * r i) = 0 := by
    rw [← hsum]; exact sum_congr rfl fun i _ => by rw [hLM, hsplit]
  have hfib := prime_pow_fiber_const I hp ha hM hcop (fun i => u₀ * r i) (fun i => v₀ * r i) hsum'
  obtain ⟨i₀, hi₀, hpr₀⟩ := hess
  set r₀ := u₀ * r i₀
  have hpu₀ : ¬ (p : ℤ) ∣ r₀ := fun hd => by
    have h3 := dvd_add
      (show (p : ℤ) ∣ u₀ * (M : ℤ) * r i₀ by
        rw [mul_right_comm]; exact dvd_mul_of_dvd_left hd _)
      (show (p : ℤ) ∣ v₀ * ((p ^ a : ℕ) : ℤ) * r i₀ from
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (by exact_mod_cast dvd_pow_self p (by omega)) v₀) _)
    rw [← add_mul, huv, one_mul] at h3; exact hpr₀ h3
  set B := p ^ (a - 1)
  let F : ℕ → Finset ι := fun t =>
    I.filter (fun i => ((p ^ a : ℕ) : ℤ) ∣ u₀ * r i - (r₀ + (t : ℤ) * (B : ℤ)))
  have hpw : (range p : Set ℕ).PairwiseDisjoint F := fun s hs t ht hst =>
    disjoint_left.mpr fun i his hit => by
      have hd : ((p ^ a : ℕ) : ℤ) ∣ ((t : ℤ) - (s : ℤ)) * (B : ℤ) := by
        have h12 := dvd_sub (mem_filter.mp his).2 (mem_filter.mp hit).2
        rwa [show u₀ * r i - (r₀ + (s : ℤ) * (B : ℤ)) - (u₀ * r i - (r₀ + (t : ℤ) * (B : ℤ))) =
          ((t : ℤ) - (s : ℤ)) * (B : ℤ) by ring1] at h12
      have hAB : ((p ^ a : ℕ) : ℤ) = (p : ℤ) * (B : ℤ) := by
        dsimp [B]; norm_cast; rw [mul_comm, ← pow_succ]; congr 1; omega
      rw [hAB] at hd
      have hBne : (B : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp.pos _).ne'
      have hpd : (p : ℤ) ∣ (t : ℤ) - (s : ℤ) := (mul_dvd_mul_iff_right hBne).mp hd
      have := mem_range.mp hs; have := mem_range.mp ht
      have := Int.eq_zero_of_abs_lt_dvd hpd (abs_lt.mpr ⟨by omega, by omega⟩); omega
  set T := (range p).biUnion F
  have hTne : T.Nonempty := ⟨i₀, mem_biUnion.mpr ⟨0, mem_range.mpr hp.pos,
    mem_filter.mpr ⟨hi₀, by simp [r₀]⟩⟩⟩
  have hTsum : ∑ i ∈ T, u i = 0 := by
    rw [sum_biUnion hpw]
    have hft : ∀ t ∈ range p, ∑ i ∈ F t, u i =
        (root (p ^ a) r₀ * ∑ i ∈ F 0, root M (v₀ * r i)) * root p (t : ℤ) := fun t _ => by
      have hrp : root (p ^ a) (r₀ + (t : ℤ) * (B : ℤ)) = root (p ^ a) r₀ * root p (t : ℤ) := by
        rw [root_add]; congr 1
        have hAB : p ^ a = p * B := by dsimp [B]; rw [mul_comm, ← pow_succ]; congr 1; omega
        rw [hAB]; exact root_mul_right (pow_pos hp.pos (a - 1)).ne' p (t : ℤ)
      calc ∑ i ∈ F t, u i
          = ∑ i ∈ F t, root (p ^ a) (r₀ + (t : ℤ) * (B : ℤ)) * root M (v₀ * r i) :=
            sum_congr rfl fun i hi => by
              dsimp [u]; rw [hLM, hsplit, (root_eq_iff hA _ _).mpr (mem_filter.mp hi).2]
        _ = root (p ^ a) (r₀ + (t : ℤ) * (B : ℤ)) * ∑ i ∈ F t, root M (v₀ * r i) :=
            (mul_sum _ _ _).symm
        _ = (root (p ^ a) r₀ * ∑ i ∈ F 0, root M (v₀ * r i)) * root p (t : ℤ) := by
            have hf := hfib r₀ (t : ℤ)
            have hFt : (I.filter fun i => (p : ℤ) ^ a ∣ u₀ * r i -
                (r₀ + (t : ℤ) * (p : ℤ) ^ (a - 1))) = F t := by ext i; simp [F, B]
            have hF0 : (I.filter fun i => (p : ℤ) ^ a ∣ u₀ * r i - r₀) = F 0 := by
              ext i; simp only [F, mem_filter, Nat.cast_pow, Nat.cast_zero, zero_mul, add_zero]
            rw [hFt, hF0] at hf; rw [hrp, hf]; ring1
    rw [sum_congr rfl hft, ← mul_sum, prime_root_sum hp, mul_zero]
  have hdis : ∀ i ∈ T, τ i ∉ T := fun i hi hτ => by
    obtain ⟨s, _, his⟩ := mem_biUnion.mp hi
    obtain ⟨t, _, hit⟩ := mem_biUnion.mp hτ
    have ⟨hiI, h1⟩ := mem_filter.mp his
    have h2 := (mem_filter.mp hit).2
    rw [hτr i hiI, mul_neg] at h2
    have h12 : (B : ℤ) ∣ 2 * r₀ + ((s : ℤ) + (t : ℤ)) * (B : ℤ) := by
      have hBA : (B : ℤ) ∣ ((p ^ a : ℕ) : ℤ) := by
        dsimp [B]; exact_mod_cast pow_dvd_pow p (by omega : a - 1 ≤ a)
      have := dvd_trans hBA (dvd_add h1 h2)
      rw [show u₀ * r i - (r₀ + (s : ℤ) * (B : ℤ)) + (-(u₀ * r i) - (r₀ + (t : ℤ) * (B : ℤ))) =
        -(2 * r₀ + ((s : ℤ) + (t : ℤ)) * (B : ℤ)) by ring1, dvd_neg] at this
      exact this
    have hB2r : (B : ℤ) ∣ 2 * r₀ := by
      have := dvd_sub h12 (dvd_mul_left (B : ℤ) ((s : ℤ) + (t : ℤ)))
      simpa using this
    rcases hk with ⟨rfl, rfl⟩ | ⟨hp2, rfl⟩
    · have h4B : (4 : ℤ) ∣ (B : ℤ) := by
        dsimp [B]; exact_mod_cast (show 2 ^ 2 ∣ 2 ^ (a - 1) from pow_dvd_pow 2 (by omega))
      have h4 : (4 : ℤ) ∣ 2 * r₀ := dvd_trans h4B hB2r
      exact hpu₀ (by omega)
    · have hpB : (p : ℤ) ∣ (B : ℤ) := by
        have : p ∣ B := by simpa [B] using pow_dvd_pow p (by omega : 1 ≤ a - 1)
        exact_mod_cast this
      have hcop2 : IsCoprime (p : ℤ) 2 := Nat.isCoprime_iff_coprime.mpr
        ((prime_two.coprime_iff_not_dvd.mpr fun h2 =>
          (hp.eq_one_or_self_of_dvd 2 h2).elim (by omega) (fun h => hp2 h.symm)).symm)
      exact hpu₀ (hcop2.dvd_of_dvd_mul_left (dvd_trans hpB hB2r))
  exact hntc (conj_disjoint_subsum hu hpf hsz hsum hτm hτi hτc
    (biUnion_subset.mpr fun t _ => filter_subset _ _) hTne hdis hTsum)

private lemma pairFree_seven_classify {ι : Type*} {I : Finset ι} {τ : ι → ι}
    {L : ℕ} {r : ι → ℤ} (hL : 0 < L)
    (hpf : PairFree (fun i => root L (r i)) I)
    (hsz : I.card = 6 ∨ I.card = 8)
    (hsum : ∑ i ∈ I, root L (r i) = 0)
    (hτm : ∀ i ∈ I, τ i ∈ I) (hτi : ∀ i ∈ I, τ (τ i) = i) (hτf : ∀ i ∈ I, τ i ≠ i)
    (hτr : ∀ i ∈ I, r (τ i) = -r i)
    (hntc : ¬ HasThreeCycle (fun i => root L (r i)) I)
    (h7L : 7 ∣ L) (h49 : ¬ 49 ∣ L) (hess : ∃ i₀ ∈ I, ¬ (7 : ℤ) ∣ r i₀) :
    I.card = 8 ∧ ∃ w : ℂ, (w = 1 ∨ w = -1) ∧
      (∀ i ∈ I, ∃ s ∈ ({6, 7, 12, 18, 24, 30, 35, 36} : Finset ℕ),
        root L (r i) = w * root 42 (s : ℤ)) ∧
      (∀ s ∈ ({6, 7, 12, 18, 24, 30, 35, 36} : Finset ℕ),
        ∃ i ∈ I, root L (r i) = w * root 42 (s : ℤ)) := by
  classical
  have hp7 : Nat.Prime 7 := prime_seven
  obtain ⟨M, rfl⟩ := h7L
  have hM : 0 < M := by omega
  have hnd : ¬ 7 ∣ M := fun ⟨k, hk⟩ => h49 ⟨k, by rw [hk]; ring1⟩
  have hcop : Coprime 7 M := hp7.coprime_iff_not_dvd.mpr hnd
  obtain ⟨u₀, v₀, huv, hsplit⟩ := bezout_root_split (by norm_num : 0 < 7) hM hcop
  let u : ι → ℂ := fun i => root (7 * M) (r i)
  have hu : ∀ i ∈ I, ‖u i‖ = 1 := fun i _ => root_norm _ _
  have hτc : ∀ i ∈ I, u (τ i) = cJ (u i) := fun i hi => by dsimp [u]; rw [hτr i hi, root_conj]
  have hsum' : ∑ i ∈ I, root (7 ^ 1) (u₀ * r i) * root M (v₀ * r i) = 0 := by
    rw [← hsum]; exact sum_congr rfl fun i _ => by rw [pow_one, ← hsplit (r i)]
  have hfib0 := prime_pow_fiber_const I hp7 le_rfl hM hcop
    (fun i => u₀ * r i) (fun i => v₀ * r i) hsum'
  let F : ℕ → Finset ι := fun t => I.filter (fun i => (7 : ℤ) ∣ u₀ * r i - (t : ℤ))
  let Φ : ℕ → ℂ := fun t => ∑ i ∈ F t, root M (v₀ * r i)
  have hΦ : ∀ t : ℕ, Φ t = Φ 0 := fun t => by
    simpa [F, Φ] using hfib0 0 (t : ℤ)
  have hpw : (range 7 : Set ℕ).PairwiseDisjoint F := fun s hs t ht hst =>
    disjoint_left.mpr fun i his hit => by
      have hd : (7 : ℤ) ∣ (t : ℤ) - (s : ℤ) := by
        simpa using dvd_sub (mem_filter.mp his).2 (mem_filter.mp hit).2
      have := mem_range.mp hs; have := mem_range.mp ht
      have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩); omega
  have hpart : (range 7).biUnion F = I := Subset.antisymm
    (biUnion_subset.mpr fun _ _ => filter_subset _ _) fun i hi => by
      set t := ((u₀ * r i) % 7).toNat
      have htc : (t : ℤ) = (u₀ * r i) % 7 := toNat_of_nonneg (emod_nonneg _ (by norm_num))
      have htlt : t < 7 := by
        have := emod_lt_of_pos (u₀ * r i) (by norm_num : (0 : ℤ) < 7); omega
      exact mem_biUnion.mpr ⟨t, mem_range.mpr htlt, mem_filter.mpr ⟨hi,
        ⟨(u₀ * r i) / 7, by rw [htc]; linarith [emod_add_mul_ediv (u₀ * r i) 7]⟩⟩⟩
  have hΦne : Φ 0 ≠ 0 := fun hz => by
    obtain ⟨i₀, hi₀, hpr₀⟩ := hess
    set t := ((u₀ * r i₀) % 7).toNat
    have htc : (t : ℤ) = (u₀ * r i₀) % 7 := toNat_of_nonneg (emod_nonneg _ (by norm_num))
    have htlt : t < 7 := by
      have := emod_lt_of_pos (u₀ * r i₀) (by norm_num : (0 : ℤ) < 7); omega
    have ht0 : t ≠ 0 := fun h0 => hpr₀ (by
      have hd : (7 : ℤ) ∣ u₀ * r i₀ := Int.dvd_of_emod_eq_zero (by omega)
      have h3 := dvd_add (show (7 : ℤ) ∣ u₀ * (M : ℤ) * r i₀ by
          rw [mul_right_comm]; exact dvd_mul_of_dvd_left hd _)
        (show (7 : ℤ) ∣ v₀ * 7 * r i₀ by exact ⟨v₀ * r i₀, by ring1⟩)
      rw [← add_mul] at h3
      have huv' : u₀ * (M : ℤ) + v₀ * 7 = 1 := by exact_mod_cast huv
      rwa [huv', one_mul] at h3)
    have hFt_ne : (F t).Nonempty := ⟨i₀, mem_filter.mpr ⟨hi₀,
      ⟨(u₀ * r i₀) / 7, by rw [htc]; linarith [emod_add_mul_ediv (u₀ * r i₀) 7]⟩⟩⟩
    have htsum : ∑ i ∈ F t, u i = 0 := by
      calc ∑ i ∈ F t, u i
          = root 7 (t : ℤ) * Φ t := by
            rw [mul_sum]; exact sum_congr rfl fun i hi => by
              dsimp [u]; rw [hsplit, (root_eq_iff (by norm_num) _ _).mpr (mem_filter.mp hi).2]
        _ = 0 := by rw [hΦ t, hz, mul_zero]
    have hdis : ∀ i ∈ F t, τ i ∉ F t := fun i hi hit => by
      have ⟨hiI, h1⟩ := mem_filter.mp hi; have h2 := (mem_filter.mp hit).2
      rw [hτr i hiI, mul_neg] at h2
      have ⟨q, hq⟩ := dvd_add h1 h2; omega
    exact hntc (conj_disjoint_subsum hu hpf hsz hsum hτm hτi hτc
      (filter_subset _ _) hFt_ne hdis htsum)
  have hge1 : ∀ t ∈ range 7, 1 ≤ (F t).card := fun t _ => card_pos.mpr (by
    by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
    exact hΦne (by rw [← hΦ t]; simp [Φ, hem]))
  have hF0_even : (F 0).card % 2 = 0 :=
    fpf_involution_even_card (F 0) τ
      (fun i hi => by
        have ⟨hiI, hd⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hτm i hiI, by
          simp only [Nat.cast_zero, sub_zero] at hd ⊢
          rw [hτr i hiI, mul_neg]; exact dvd_neg.mpr hd⟩)
      (fun i hi => hτi i (mem_filter.mp hi).1)
      (fun i hi => hτf i (mem_filter.mp hi).1)
  have hsumc : ∑ t ∈ range 7, (F t).card = I.card := by rw [← card_biUnion hpw, hpart]
  have h1 := hge1 0 (by simp); have h2 := hge1 1 (by simp); have h3 := hge1 2 (by simp)
  have h4 := hge1 3 (by simp); have h5 := hge1 4 (by simp); have h6 := hge1 5 (by simp)
  have h7 := hge1 6 (by simp)
  simp only [sum_range_succ, sum_range_zero, zero_add] at hsumc
  have hI8 : I.card = 8 := by omega
  have hc0 : (F 0).card = 2 := by omega
  have hct : ∀ t : ℕ, 1 ≤ t → t ≤ 6 → (F t).card = 1 := fun t ht1 ht6 => by
    interval_cases t <;> omega
  set w := Φ 1
  have hwn : ‖w‖ = 1 := by
    obtain ⟨i₁, hi₁⟩ := card_eq_one.mp (hct 1 le_rfl (by norm_num))
    simp only [w, Φ, hi₁, sum_singleton, root_norm]
  have hwc : cJ w = w := by
    obtain ⟨i₁, hi₁⟩ := card_eq_one.mp (hct 1 le_rfl (by norm_num))
    have hi₁m : i₁ ∈ F 1 := by simp [hi₁]
    have hτ1 : τ i₁ ∈ F 6 := by
      have ⟨hiI, ⟨q, hq⟩⟩ := mem_filter.mp hi₁m
      exact mem_filter.mpr ⟨hτm i₁ hiI,
        ⟨-q - 1, by rw [hτr i₁ hiI]; push_cast at hq ⊢; linarith⟩⟩
    obtain ⟨i₆, hi₆⟩ := card_eq_one.mp (hct 6 (by norm_num) le_rfl)
    have heq6 : τ i₁ = i₆ := mem_singleton.mp (hi₆ ▸ hτ1)
    calc cJ w = cJ (root M (v₀ * r i₁)) := by simp [w, Φ, hi₁]
      _ = root M (v₀ * r (τ i₁)) := by rw [root_conj, hτr i₁ (mem_filter.mp hi₁m).1, mul_neg]
      _ = Φ 6 := by simp [Φ, hi₆, heq6]
      _ = w := by rw [hΦ 6, ← hΦ 1]
  have hwpm : w = 1 ∨ w = -1 := unit_eq_pm_one_of_conj hwn hwc
  have hFt_val : ∀ t : ℕ, 1 ≤ t → t ≤ 6 → ∃ i ∈ F t,
      F t = {i} ∧ u i = w * root 42 ((6 * t : ℕ) : ℤ) := fun t ht1 ht6 => by
    obtain ⟨i, hi⟩ := card_eq_one.mp (hct t ht1 ht6)
    have him : i ∈ F t := by simp [hi]
    have hrv : root M (v₀ * r i) = w := by
      have : Φ t = w := by rw [hΦ t, ← hΦ 1]
      simpa [Φ, hi] using this
    have hr7 : root 7 (t : ℤ) = root 42 ((6 * t : ℕ) : ℤ) := by
      simpa using (root_mul_left (by norm_num : (6 : ℕ) ≠ 0) 7 (t : ℤ)).symm
    refine ⟨i, him, hi, ?_⟩
    dsimp [u]; rw [hsplit, (root_eq_iff (by norm_num) _ _).mpr (mem_filter.mp him).2,
      hrv, hr7, mul_comm]; push_cast; rfl
  obtain ⟨a₀, b₀, hab₀, hF0eq⟩ := card_eq_two.mp hc0
  have hF0u : ∀ x ∈ F 0, u x = root M (v₀ * r x) := fun x hx => by
    have hd : (7 : ℤ) ∣ u₀ * r x - 0 := by simpa using (mem_filter.mp hx).2
    dsimp [u]; rw [hsplit, (root_eq_iff (by norm_num) _ _).mpr hd, root_zero, one_mul]
  have hab_sum : u a₀ + u b₀ = w := by
    have haF : a₀ ∈ F 0 := by simp [hF0eq]
    have hbF : b₀ ∈ F 0 := by simp [hF0eq]
    calc u a₀ + u b₀ = root M (v₀ * r a₀) + root M (v₀ * r b₀) := by
          rw [hF0u a₀ haF, hF0u b₀ hbF]
      _ = Φ 0 := by simp only [Φ, hF0eq, sum_pair hab₀]
      _ = w := (hΦ 1).symm
  have hr6p : root 6 1 = root 42 7 := by
    simpa using (root_mul_left (by norm_num : (7 : ℕ) ≠ 0) 6 1).symm
  have hr6n : root 6 (-1) = root 42 35 := by
    rw [show root 6 (-1) = root 6 5 from (root_eq_iff (by norm_num) _ _).mpr ⟨-1, by norm_num⟩]
    simpa using (root_mul_left (by norm_num : (7 : ℕ) ≠ 0) 6 5).symm
  have hF0_pair := unit_add_eq_unit (hu a₀ (mem_filter.mp (by simp [hF0eq] : a₀ ∈ F 0)).1)
    (hu b₀ (mem_filter.mp (by simp [hF0eq] : b₀ ∈ F 0)).1) hwn hab_sum
  rw [hr6p, hr6n] at hF0_pair
  refine ⟨hI8, w, hwpm, fun i hi => ?_, fun s hs => ?_⟩
  · obtain ⟨t, ht, hit⟩ := mem_biUnion.mp (hpart ▸ hi)
    have ht7 := mem_range.mp ht
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · rw [hF0eq] at hit
      rcases mem_insert.mp hit with rfl | hb
      · rcases hF0_pair with ⟨h, _⟩ | ⟨h, _⟩
        · exact ⟨7, by simp, h⟩
        · exact ⟨35, by simp, h⟩
      · rw [mem_singleton.mp hb]
        rcases hF0_pair with ⟨_, h⟩ | ⟨_, h⟩
        · exact ⟨35, by simp, h⟩
        · exact ⟨7, by simp, h⟩
    · obtain ⟨j, _, hj, hju⟩ := hFt_val t htp (by omega)
      have hij : i = j := mem_singleton.mp (hj ▸ hit); rw [hij]
      refine ⟨6 * t, ?_, hju⟩
      interval_cases t <;> simp
  · have hFsub : ∀ t, F t ⊆ I := fun t => filter_subset _ _
    have haI : a₀ ∈ I := hFsub 0 (by simp [hF0eq])
    have hbI : b₀ ∈ I := hFsub 0 (by simp [hF0eq])
    fin_cases hs
    · obtain ⟨j, hj, _, hju⟩ := hFt_val 1 le_rfl (by norm_num); exact ⟨j, hFsub 1 hj, hju⟩
    · rcases hF0_pair with ⟨h, _⟩ | ⟨_, h⟩
      · exact ⟨a₀, haI, h⟩
      · exact ⟨b₀, hbI, h⟩
    · obtain ⟨j, hj, _, hju⟩ := hFt_val 2 (by norm_num) (by norm_num); exact ⟨j, hFsub 2 hj, hju⟩
    · obtain ⟨j, hj, _, hju⟩ := hFt_val 3 (by norm_num) (by norm_num); exact ⟨j, hFsub 3 hj, hju⟩
    · obtain ⟨j, hj, _, hju⟩ := hFt_val 4 (by norm_num) (by norm_num); exact ⟨j, hFsub 4 hj, hju⟩
    · obtain ⟨j, hj, _, hju⟩ := hFt_val 5 (by norm_num) (by norm_num); exact ⟨j, hFsub 5 hj, hju⟩
    · rcases hF0_pair with ⟨_, h⟩ | ⟨h, _⟩
      · exact ⟨b₀, hbI, h⟩
      · exact ⟨a₀, haI, h⟩
    · obtain ⟨j, hj, _, hju⟩ := hFt_val 6 (by norm_num) (by norm_num); exact ⟨j, hFsub 6 hj, hju⟩

private lemma mu12_pairFree_no_sum {ι : Type*} {S : Finset ι} {m : ι → ℤ}
    (hpf : PairFree (fun i => root 12 (m i)) S)
    (hno3 : ∀ i ∈ S, ¬ (3 : ℤ) ∣ m i)
    {c : ℤ} (hc : c = 0 ∨ c = 1 ∨ c = -1)
    (hsum : ∑ i ∈ S, root 12 (m i) = (c : ℂ))
    (hcard : (c = 0 ∧ 1 ≤ S.card) ∨ (c ≠ 0 ∧ S.card = 4)) : False := by
  classical
  have h12 : ∀ e : ℤ, root 12 e = root 3 e * root 4 (-e) := fun e => by
    rw [← root_mul_right (by norm_num : (4 : ℕ) ≠ 0) 3 e,
      ← root_mul_left (by norm_num : (3 : ℕ) ≠ 0) 4 (-e), ← root_add]
    congr 1; ring1
  let ι' := Option ι
  let S' : Finset ι' := insert none (S.image some)
  let r' : ι' → ℤ := fun o => match o with | none => 0 | some i => m i
  let b' : ι' → ℤ := fun o => match o with | none => 2 | some i => -m i
  have hnone : (none : ι') ∉ S.image some := by simp
  have hfib_eq : ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      (∑ i ∈ S with (3 : ℤ) ∣ m i - (k : ℤ), root 4 (-m i)) = -(c : ℂ) := fun k hk1 hk2 => by
    have hF0 : ∀ i ∈ S, ¬ (3 : ℤ) ∣ m i - 0 := fun i hi hd => hno3 i hi (by simpa using hd)
    rcases hc with rfl | rfl | rfl
    · have hs0 : ∑ i ∈ S, root (3 ^ 1) (m i) * root 4 (-m i) = 0 := by
        rw [pow_one]; simpa [← h12] using hsum
      have hf := prime_pow_fiber_const S prime_three le_rfl (by norm_num) (by norm_num)
        m (fun i => -m i) hs0 0 (k : ℤ)
      simp only [Nat.sub_self, pow_one, pow_zero, mul_one, zero_add] at hf
      change (∑ i ∈ S with (3 : ℤ) ∣ m i - (k : ℤ), root 4 (-m i)) =
        ∑ i ∈ S with (3 : ℤ) ∣ m i - 0, root 4 (-m i) at hf
      rw [hf, sum_eq_zero fun i hi => absurd (mem_filter.mp hi).2 (hF0 i (mem_filter.mp hi).1)]
      simp
    · have hs1 : ∑ o ∈ S', root (3 ^ 1) (r' o) * root 4 (b' o) = 0 := by
        rw [pow_one, sum_insert hnone, sum_image (Option.some_injective ι).injOn]
        simp only [r', b', root_zero, one_mul, ← h12]
        rw [show root 4 2 = -1 from root_half (by norm_num : 0 < 2), hsum]; simp
      have hf := prime_pow_fiber_const S' prime_three le_rfl (by norm_num) (by norm_num)
        r' b' hs1 0 (k : ℤ)
      simp only [Nat.sub_self, pow_one, pow_zero, mul_one, zero_add] at hf
      have hl : (∑ o ∈ S' with (3 : ℤ) ∣ r' o - (k : ℤ), root 4 (b' o)) =
          ∑ i ∈ S with (3 : ℤ) ∣ m i - (k : ℤ), root 4 (-m i) := by
        rw [filter_insert, if_neg (by dsimp [r']; omega), filter_image,
          sum_image (fun x _ y _ h => Option.some.inj h)]
      have hr : (∑ o ∈ S' with (3 : ℤ) ∣ r' o - 0, root 4 (b' o)) = -1 := by
        rw [filter_insert, if_pos (by simp [r']), sum_insert (by simp), filter_image,
          sum_eq_zero fun o ho => by
            obtain ⟨i, hi, rfl⟩ := mem_image.mp ho
            exact absurd (mem_filter.mp hi).2 (hF0 i (mem_filter.mp hi).1), add_zero]
        exact root_half (by norm_num : 0 < 2)
      change (∑ o ∈ S' with (3 : ℤ) ∣ r' o - (k : ℤ), root 4 (b' o)) =
        ∑ o ∈ S' with (3 : ℤ) ∣ r' o - 0, root 4 (b' o) at hf
      rw [hl, hr] at hf; simpa using hf
    · let b'' : ι' → ℤ := fun o => match o with | none => 0 | some i => -m i
      have hs2 : ∑ o ∈ S', root (3 ^ 1) (r' o) * root 4 (b'' o) = 0 := by
        rw [pow_one, sum_insert hnone, sum_image (Option.some_injective ι).injOn]
        simp only [r', b'', root_zero, one_mul, ← h12, hsum]; push_cast; ring1
      have hf := prime_pow_fiber_const S' prime_three le_rfl (by norm_num) (by norm_num)
        r' b'' hs2 0 (k : ℤ)
      simp only [Nat.sub_self, pow_one, pow_zero, mul_one, zero_add] at hf
      have hl : (∑ o ∈ S' with (3 : ℤ) ∣ r' o - (k : ℤ), root 4 (b'' o)) =
          ∑ i ∈ S with (3 : ℤ) ∣ m i - (k : ℤ), root 4 (-m i) := by
        rw [filter_insert, if_neg (by dsimp [r']; omega), filter_image,
          sum_image (fun x _ y _ h => Option.some.inj h)]
      have hr : (∑ o ∈ S' with (3 : ℤ) ∣ r' o - 0, root 4 (b'' o)) = 1 := by
        rw [filter_insert, if_pos (by simp [r']), sum_insert (by simp), filter_image,
          sum_eq_zero fun o ho => by
            obtain ⟨i, hi, rfl⟩ := mem_image.mp ho
            exact absurd (mem_filter.mp hi).2 (hF0 i (mem_filter.mp hi).1), add_zero]
        exact root_zero 4
      change (∑ o ∈ S' with (3 : ℤ) ∣ r' o - (k : ℤ), root 4 (b'' o)) =
        ∑ o ∈ S' with (3 : ℤ) ∣ r' o - 0, root 4 (b'' o) at hf
      rw [hl, hr] at hf; simpa using hf
  have hfib_card : ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      (S.filter (fun i => (3 : ℤ) ∣ m i - (k : ℤ))).card = c.natAbs := fun k hk1 hk2 => by
    set Fk := S.filter (fun i => (3 : ℤ) ∣ m i - (k : ℤ))
    let G : ℕ → Finset ι := fun j => Fk.filter (fun i => (4 : ℤ) ∣ -m i - (j : ℤ))
    have hpw : (range 4 : Set ℕ).PairwiseDisjoint G := fun a ha b hb hab =>
      disjoint_left.mpr fun i hia hib => by
        have hd : (4 : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
          simpa using dvd_sub (mem_filter.mp hia).2 (mem_filter.mp hib).2
        have := mem_range.mp ha; have := mem_range.mp hb
        have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩); omega
    have hpart : (range 4).biUnion G = Fk := Subset.antisymm
      (biUnion_subset.mpr fun _ _ => filter_subset _ _) fun i hi => by
        set j := ((-m i) % 4).toNat
        have hjc : (j : ℤ) = (-m i) % 4 := toNat_of_nonneg (emod_nonneg _ (by norm_num))
        have hjlt : j < 4 := by
          have := emod_lt_of_pos (-m i) (by norm_num : (0 : ℤ) < 4); omega
        exact mem_biUnion.mpr ⟨j, mem_range.mpr hjlt, mem_filter.mpr ⟨hi,
          ⟨(-m i) / 4, by rw [hjc]; linarith [emod_add_mul_ediv (-m i) 4]⟩⟩⟩
    have hexcl : ∀ a : ℕ, (G a).card = 0 ∨ (G (a + 2)).card = 0 := fun a => by
      by_contra hboth; simp only [not_or, ← Nat.pos_iff_ne_zero, card_pos] at hboth
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hboth
      have ⟨hxF, hx4⟩ := mem_filter.mp hx; have ⟨hyF, hy4⟩ := mem_filter.mp hy
      have ⟨hxS, hx3⟩ := mem_filter.mp hxF; have ⟨hyS, hy3⟩ := mem_filter.mp hyF
      refine hpf x hxS y hyS ((root_add_zero_iff (by norm_num : 0 < 6) _ _).mpr ?_)
      obtain ⟨q1, hq1⟩ := hx3; obtain ⟨q2, hq2⟩ := hy3
      obtain ⟨s1, hs1⟩ := hx4; obtain ⟨s2, hs2⟩ := hy4
      push_cast at hs2
      have hd3 : (3 : ℤ) ∣ m x - m y - 6 := ⟨q1 - q2 - 2, by linarith⟩
      have hd4 : (4 : ℤ) ∣ m x - m y - 6 := ⟨s2 - s1 - 1, by linarith⟩
      have hcp : IsCoprime (3 : ℤ) 4 := ⟨-1, 1, by norm_num⟩
      exact hcp.mul_dvd hd3 hd4
    have hsumG : ((G 0).card : ℂ) + ((G 1).card : ℂ) * I - ((G 2).card : ℂ) -
        ((G 3).card : ℂ) * I = -(c : ℂ) := by
      have hs := hfib_eq k hk1 hk2
      change (∑ i ∈ Fk, root 4 (-m i)) = -(c : ℂ) at hs
      rw [← hpart, sum_biUnion hpw] at hs
      have hgj : ∀ j ∈ range 4, ∑ i ∈ G j, root 4 (-m i) = ((G j).card : ℂ) * root 4 (j : ℤ) :=
        fun j _ => by
          calc ∑ i ∈ G j, root 4 (-m i) = ∑ _i ∈ G j, root 4 (j : ℤ) :=
                sum_congr rfl fun i hi => (root_eq_iff (by norm_num) _ _).mpr (mem_filter.mp hi).2
            _ = ((G j).card : ℂ) * root 4 (j : ℤ) := by simp
      rw [sum_congr rfl hgj] at hs
      simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, root_zero, mul_one,
        Nat.cast_one, root_quarter] at hs
      have hr2 : root 4 (2 : ℤ) = -1 := root_half (by norm_num : 0 < 2)
      have hr3 : root 4 (3 : ℤ) = -I := by
        have h := root_add_half (by norm_num : 0 < 2) 1
        rw [root_quarter] at h; simpa using h
      simp only [Nat.cast_ofNat, hr2, hr3] at hs
      linear_combination hs
    have hre : ((G 0).card : ℤ) - ((G 2).card : ℤ) = -c := by
      have := congr_arg Complex.re hsumG
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.natCast_re,
        Complex.natCast_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.intCast_re,
        mul_zero, mul_one, sub_zero, add_zero] at this
      exact_mod_cast this
    have him : ((G 1).card : ℤ) - ((G 3).card : ℤ) = 0 := by
      have := congr_arg Complex.im hsumG
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.natCast_re,
        Complex.natCast_im, Complex.I_re, Complex.I_im, Complex.neg_im, Complex.intCast_im,
        mul_zero, mul_one, zero_add, add_zero, sub_zero, neg_zero] at this
      exact_mod_cast this
    have hkc : Fk.card = (G 0).card + (G 1).card + (G 2).card + (G 3).card := by
      rw [← hpart, card_biUnion hpw]; simp [sum_range_succ, add_assoc]
    have he0 : (G 0).card = 0 ∨ (G 2).card = 0 := hexcl 0
    have he1 : (G 1).card = 0 ∨ (G 3).card = 0 := hexcl 1
    rcases hc with rfl | rfl | rfl
    · change Fk.card = 0; omega
    · change Fk.card = 1; omega
    · change Fk.card = 1; omega
  have hSc : S.card = (S.filter (fun i => (3 : ℤ) ∣ m i - 1)).card +
      (S.filter (fun i => (3 : ℤ) ∣ m i - 2)).card := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun i h1 h2 => by
      have ⟨q1, hq1⟩ := (mem_filter.mp h1).2; have ⟨q2, hq2⟩ := (mem_filter.mp h2).2; omega)]
    congr 1; refine (Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
      fun i hi => ?_).symm
    have h0 := hno3 i hi
    have hrem : m i % 3 = 1 ∨ m i % 3 = 2 := by
      have := emod_nonneg (m i) (by norm_num : (3 : ℤ) ≠ 0)
      have := emod_lt_of_pos (m i) (by norm_num : (0 : ℤ) < 3)
      have : m i % 3 ≠ 0 := fun hz => h0 (Int.dvd_of_emod_eq_zero hz)
      omega
    rcases hrem with h1 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨hi, ⟨m i / 3, by
        linarith [emod_add_mul_ediv (m i) 3]⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi, ⟨m i / 3, by
        linarith [emod_add_mul_ediv (m i) 3]⟩⟩)
  have hc1 := hfib_card 1 le_rfl (by norm_num); rw [Nat.cast_one] at hc1
  have hc2 := hfib_card 2 (by norm_num) le_rfl; rw [Nat.cast_ofNat] at hc2
  rw [hc1, hc2] at hSc
  rcases hc with rfl | rfl | rfl
  · simp only [Int.natAbs_zero] at hSc; rcases hcard with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
  · simp only [Int.natAbs_one] at hSc; rcases hcard with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
  · simp only [Int.natAbs_neg, Int.natAbs_one] at hSc; rcases hcard with ⟨h, _⟩ | ⟨_, h⟩ <;> omega

private lemma pairFree_sixty_classify {ι : Type*} {I : Finset ι} {τ : ι → ι}
    {s : ι → ℤ}
    (hpf : PairFree (fun i => root 60 (s i)) I)
    (hsz : I.card = 6 ∨ I.card = 8)
    (hsum : ∑ i ∈ I, root 60 (s i) = 0)
    (hτm : ∀ i ∈ I, τ i ∈ I) (hτi : ∀ i ∈ I, τ (τ i) = i) (hτf : ∀ i ∈ I, τ i ≠ i)
    (hτs : ∀ i ∈ I, s (τ i) = -s i)
    (hno4 : ∀ i ∈ I, ¬ (15 : ℤ) ∣ s i)
    (hntc : ¬ HasThreeCycle (fun i => root 60 (s i)) I) :
    ∃ (w : ℂ) (S : Finset ℕ), (w = 1 ∨ w = -1) ∧
      ((I.card = 6 ∧ S = {10, 12, 24, 36, 48, 50}) ∨
       (I.card = 8 ∧ (S = {10, 12, 14, 26, 34, 46, 48, 50} ∨
         S = {2, 10, 22, 24, 36, 38, 50, 58}))) ∧
      (∀ i ∈ I, ∃ t ∈ S, root 60 (s i) = w * root 60 (t : ℤ)) ∧
      (∀ t ∈ S, ∃ i ∈ I, root 60 (s i) = w * root 60 (t : ℤ)) := by
  classical
  have hp5 : Nat.Prime 5 := prime_five
  let u : ι → ℂ := fun i => root 60 (s i)
  have hu : ∀ i ∈ I, ‖u i‖ = 1 := fun i _ => root_norm _ _
  have hτc : ∀ i ∈ I, u (τ i) = cJ (u i) := fun i hi => by dsimp [u]; rw [hτs i hi, root_conj]
  have h60 : ∀ e : ℤ, root 60 e = root 5 (-2 * e) * root 12 (5 * e) := fun e => by
    rw [← root_mul_right (by norm_num : (12 : ℕ) ≠ 0) 5 (-2 * e),
      ← root_mul_left (by norm_num : (5 : ℕ) ≠ 0) 12 (5 * e), ← root_add]
    congr 1; ring1
  have hsum' : ∑ i ∈ I, root (5 ^ 1) (-2 * s i) * root 12 (5 * s i) = 0 := by
    rw [← hsum]; exact sum_congr rfl fun i _ => by rw [pow_one, ← h60 (s i)]
  have hfib0 := prime_pow_fiber_const I hp5 le_rfl (by norm_num) (by norm_num)
    (fun i => -2 * s i) (fun i => 5 * s i) hsum'
  let F : ℕ → Finset ι := fun t => I.filter (fun i => (5 : ℤ) ∣ -2 * s i - (t : ℤ))
  let Φ : ℕ → ℂ := fun t => ∑ i ∈ F t, root 12 (5 * s i)
  have hΦ : ∀ t : ℕ, Φ t = Φ 0 := fun t => by simpa [F, Φ] using hfib0 0 (t : ℤ)
  have hpw : (range 5 : Set ℕ).PairwiseDisjoint F := fun a ha b hb hab =>
    disjoint_left.mpr fun i hia hib => by
      have hd : (5 : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
        simpa using dvd_sub (mem_filter.mp hia).2 (mem_filter.mp hib).2
      have := mem_range.mp ha; have := mem_range.mp hb
      have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩); omega
  have hpart : (range 5).biUnion F = I := Subset.antisymm
    (biUnion_subset.mpr fun _ _ => filter_subset _ _) fun i hi => by
      set t := ((-2 * s i) % 5).toNat
      have htc : (t : ℤ) = (-2 * s i) % 5 := toNat_of_nonneg (emod_nonneg _ (by norm_num))
      have htlt : t < 5 := by
        have := emod_lt_of_pos (-2 * s i) (by norm_num : (0 : ℤ) < 5); omega
      exact mem_biUnion.mpr ⟨t, mem_range.mpr htlt, mem_filter.mpr ⟨hi,
        ⟨(-2 * s i) / 5, by rw [htc]; linarith [emod_add_mul_ediv (-2 * s i) 5]⟩⟩⟩
  have hF0u : ∀ i ∈ F 0, u i = root 12 (5 * s i) := fun i hi => by
    have hd : (5 : ℤ) ∣ -2 * s i - 0 := by simpa using (mem_filter.mp hi).2
    dsimp [u]; rw [h60, (root_eq_iff (by norm_num) _ _).mpr hd, root_zero, one_mul]
  have hF0_pf : PairFree (fun i => root 12 (5 * s i)) (F 0) := fun x hx y hy hxy =>
    hpf x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      (by change u x + u y = 0; rwa [hF0u x hx, hF0u y hy])
  have hF0_no3 : ∀ i ∈ F 0, ¬ (3 : ℤ) ∣ 5 * s i := fun i hi hd3 => by
    have ⟨hiI, hd5⟩ := mem_filter.mp hi
    simp only [Nat.cast_zero, sub_zero] at hd5
    exact hno4 i hiI (by omega)
  have hτ_map : ∀ t : ℕ, 1 ≤ t → t ≤ 4 → ∀ i ∈ F t, τ i ∈ F (5 - t) := fun t ht1 ht4 i hi => by
    have ⟨hiI, ⟨q, hq⟩⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hτm i hiI, ⟨-q - 1, ?_⟩⟩
    rw [hτs i hiI, Nat.cast_sub (by omega : t ≤ 5)]; push_cast at hq ⊢; linarith
  have hF_sym : ∀ t : ℕ, 1 ≤ t → t ≤ 4 → (F t).card = (F (5 - t)).card := fun t ht1 ht4 => by
    refine card_bij (fun i _ => τ i) (hτ_map t ht1 ht4)
      (fun x hx y hy hxy => by
        rw [← hτi x (mem_filter.mp hx).1, hxy, hτi y (mem_filter.mp hy).1])
      fun y hy => ⟨τ y, ?_, hτi y (mem_filter.mp hy).1⟩
    have := hτ_map (5 - t) (by omega) (by omega) y hy
    rwa [show 5 - (5 - t) = t by omega] at this
  have hΦne : Φ 0 ≠ 0 := fun hz => by
    have hem : ∀ t : ℕ, 1 ≤ t → t ≤ 4 → F t = ∅ := fun t ht1 ht4 => by
      by_contra hne; push Not at hne
      have htsum : ∑ i ∈ F t, u i = 0 := by
        calc ∑ i ∈ F t, u i = root 5 (t : ℤ) * Φ t := by
              rw [mul_sum]; exact sum_congr rfl fun i hi => by
                dsimp [u]; rw [h60, (root_eq_iff (by norm_num) _ _).mpr (mem_filter.mp hi).2]
          _ = 0 := by rw [hΦ t, hz, mul_zero]
      have hdis : ∀ i ∈ F t, τ i ∉ F t := fun i hi hit => by
        have ⟨hiI, ⟨q1, hq1⟩⟩ := mem_filter.mp hi; have ⟨q2, hq2⟩ := (mem_filter.mp hit).2
        rw [hτs i hiI] at hq2; omega
      exact hntc (conj_disjoint_subsum hu hpf hsz hsum hτm hτi hτc
        (filter_subset _ _) hne hdis htsum)
    have hF0c : (F 0).card = I.card := by
      rw [← hpart, card_biUnion hpw]
      simp [sum_range_succ, hem 1 le_rfl (by norm_num), hem 2 (by norm_num) (by norm_num),
        hem 3 (by norm_num) (by norm_num), hem 4 (by norm_num) le_rfl]
    exact mu12_pairFree_no_sum hF0_pf hF0_no3 (c := 0) (Or.inl rfl)
      (by simpa [Φ] using hz) (Or.inl ⟨rfl, by omega⟩)
  have hge1 : ∀ t ∈ range 5, 1 ≤ (F t).card := fun t _ => card_pos.mpr (by
    by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
    exact hΦne (by rw [← hΦ t]; simp [Φ, hem]))
  have hF0_even : (F 0).card % 2 = 0 :=
    fpf_involution_even_card (F 0) τ
      (fun i hi => by
        have ⟨hiI, hd⟩ := mem_filter.mp hi
        simp only [Nat.cast_zero, sub_zero] at hd
        exact mem_filter.mpr ⟨hτm i hiI, by rw [hτs i hiI]; simpa using dvd_neg.mpr hd⟩)
      (fun i hi => hτi i (mem_filter.mp hi).1)
      (fun i hi => hτf i (mem_filter.mp hi).1)
  have hsumc : (F 0).card + 2 * (F 1).card + 2 * (F 2).card = I.card := by
    have hc : ∑ t ∈ range 5, (F t).card = I.card := by rw [← card_biUnion hpw, hpart]
    simp only [sum_range_succ, sum_range_zero, zero_add] at hc
    have h14 : (F 1).card = (F 4).card := hF_sym 1 le_rfl (by norm_num)
    have h23 : (F 2).card = (F 3).card := hF_sym 2 (by norm_num) (by norm_num)
    omega
  have hc0p := hge1 0 (by simp); have hc1p := hge1 1 (by simp); have hc2p := hge1 2 (by simp)
  have hsingle_pm : ∀ t : ℕ, 1 ≤ t → t ≤ 4 → (F t).card = 1 →
      Φ 0 = 1 ∨ Φ 0 = -1 := fun t ht1 ht4 h1 => by
    obtain ⟨i₁, hi₁⟩ := card_eq_one.mp h1
    have hi₁m : i₁ ∈ F t := by simp [hi₁]
    obtain ⟨i₂, hi₂⟩ := card_eq_one.mp ((hF_sym t ht1 ht4).symm.trans h1)
    have heq2 : τ i₁ = i₂ := mem_singleton.mp (hi₂ ▸ hτ_map t ht1 ht4 i₁ hi₁m)
    have hn : ‖Φ 0‖ = 1 := by rw [← hΦ t]; simp [Φ, hi₁, root_norm]
    have hcj : cJ (Φ 0) = Φ 0 := by
      calc cJ (Φ 0) = cJ (root 12 (5 * s i₁)) := by rw [← hΦ t]; simp [Φ, hi₁]
        _ = root 12 (5 * s (τ i₁)) := by rw [root_conj, hτs i₁ (mem_filter.mp hi₁m).1, mul_neg]
        _ = Φ (5 - t) := by simp [Φ, hi₂, heq2]
        _ = Φ 0 := hΦ (5 - t)
    exact unit_eq_pm_one_of_conj hn hcj
  have hno_411 : ¬ ((F 0).card = 4 ∧ (F 1).card = 1 ∧ (F 2).card = 1) := fun ⟨h0, h1, _⟩ => by
    rcases hsingle_pm 1 le_rfl (by norm_num) h1 with hw | hw
    · exact mu12_pairFree_no_sum hF0_pf hF0_no3 (c := 1) (Or.inr (Or.inl rfl))
        (by simpa [Φ] using hw) (Or.inr ⟨by norm_num, h0⟩)
    · exact mu12_pairFree_no_sum hF0_pf hF0_no3 (c := -1) (Or.inr (Or.inr rfl))
        (by simpa [Φ] using hw) (Or.inr ⟨by norm_num, h0⟩)
  have hfib1 : ∀ t : ℕ, t < 5 → (F t).card = 1 → ‖Φ 0‖ = 1 →
      ∃ i ∈ I, F t = {i} ∧ u i = Φ 0 * root 60 ((12 * t : ℕ) : ℤ) := fun t _ h1 _ => by
    obtain ⟨i, hi⟩ := card_eq_one.mp h1
    have him : i ∈ F t := by simp [hi]
    have hrv : root 12 (5 * s i) = Φ 0 := by rw [← hΦ t]; simp [Φ, hi]
    have hr5 : root 5 (t : ℤ) = root 60 ((12 * t : ℕ) : ℤ) := by
      simpa using (root_mul_left (by norm_num : (12 : ℕ) ≠ 0) 5 (t : ℤ)).symm
    refine ⟨i, (mem_filter.mp him).1, hi, ?_⟩
    dsimp [u]; rw [h60, (root_eq_iff (by norm_num) _ _).mpr (mem_filter.mp him).2,
      hrv, hr5, mul_comm]; push_cast; rfl
  have hfib2 : ∀ t : ℕ, t < 5 → (F t).card = 2 → ‖Φ 0‖ = 1 →
      ∃ a ∈ I, ∃ b ∈ I, F t = {a, b} ∧
        u a = Φ 0 * root 60 ((12 * t + 10) % 60 : ℕ) ∧
        u b = Φ 0 * root 60 ((12 * t + 50) % 60 : ℕ) := fun t _ h2 hwn => by
    obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp h2
    have ham : a ∈ F t := by simp [heq]
    have hbm : b ∈ F t := by simp [heq]
    have hsum2 : root 12 (5 * s a) + root 12 (5 * s b) = Φ 0 := by
      rw [← hΦ t]; simp [Φ, heq, sum_pair hab]
    have hr5 : root 5 (t : ℤ) = root 60 ((12 * t : ℕ) : ℤ) := by
      simpa using (root_mul_left (by norm_num : (12 : ℕ) ≠ 0) 5 (t : ℤ)).symm
    have h6p : root 5 (t : ℤ) * root 6 1 = root 60 (((12 * t + 10) % 60 : ℕ) : ℤ) := by
      rw [hr5, show root 6 1 = root 60 10 by
        simpa using (root_mul_left (by norm_num : (10 : ℕ) ≠ 0) 6 1).symm, ← root_add]
      exact (root_eq_iff (by norm_num) _ _).mpr ⟨((12 * t + 10) / 60 : ℕ), by omega⟩
    have h6n : root 5 (t : ℤ) * root 6 (-1) = root 60 (((12 * t + 50) % 60 : ℕ) : ℤ) := by
      rw [hr5, show root 6 (-1) = root 60 50 by
        rw [show root 6 (-1) = root 6 5 from (root_eq_iff (by norm_num) _ _).mpr ⟨-1, by norm_num⟩]
        simpa using (root_mul_left (by norm_num : (10 : ℕ) ≠ 0) 6 5).symm, ← root_add]
      exact (root_eq_iff (by norm_num) _ _).mpr ⟨((12 * t + 50) / 60 : ℕ), by omega⟩
    have hua : ∀ x ∈ F t, u x = root 5 (t : ℤ) * root 12 (5 * s x) := fun x hx => by
      dsimp [u]; rw [h60, (root_eq_iff (by norm_num) _ _).mpr (mem_filter.mp hx).2]
    rcases unit_add_eq_unit (root_norm _ _) (root_norm _ _) hwn hsum2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · exact ⟨a, (mem_filter.mp ham).1, b, (mem_filter.mp hbm).1, heq,
        by rw [hua a ham, h1, ← h6p]; ring1, by rw [hua b hbm, h2', ← h6n]; ring1⟩
    · exact ⟨b, (mem_filter.mp hbm).1, a, (mem_filter.mp ham).1, by rw [pair_comm]; exact heq,
        by rw [hua b hbm, h2', ← h6p]; ring1, by rw [hua a ham, h1, ← h6n]; ring1⟩
  have hcases : ((F 0).card = 2 ∧ (F 1).card = 1 ∧ (F 2).card = 1 ∧ I.card = 6) ∨
      ((F 0).card = 2 ∧ (F 1).card = 1 ∧ (F 2).card = 2 ∧ I.card = 8) ∨
      ((F 0).card = 2 ∧ (F 1).card = 2 ∧ (F 2).card = 1 ∧ I.card = 8) := by omega
  have h14 := hF_sym 1 le_rfl (by norm_num)
  have h23 := hF_sym 2 (by norm_num) (by norm_num)
  rcases hcases with ⟨hc0, hc1, hc2, hIc⟩ | ⟨hc0, hc1, hc2, hIc⟩ | ⟨hc0, hc1, hc2, hIc⟩
  · have hwpm := hsingle_pm 1 le_rfl (by norm_num) hc1
    have hwn : ‖Φ 0‖ = 1 := by rcases hwpm with h | h <;> simp [h]
    obtain ⟨a0, ha0, b0, hb0, hE0, hua0, hub0⟩ := hfib2 0 (by norm_num) hc0 hwn
    obtain ⟨i1, hi1, hE1, hui1⟩ := hfib1 1 (by norm_num) hc1 hwn
    obtain ⟨i2, hi2, hE2, hui2⟩ := hfib1 2 (by norm_num) hc2 hwn
    obtain ⟨i3, hi3, hE3, hui3⟩ := hfib1 3 (by norm_num) (h23.symm.trans hc2) hwn
    obtain ⟨i4, hi4, hE4, hui4⟩ := hfib1 4 (by norm_num) (h14.symm.trans hc1) hwn
    refine ⟨Φ 0, {10, 12, 24, 36, 48, 50}, hwpm, Or.inl ⟨hIc, rfl⟩, fun i hi => ?_, fun t ht => ?_⟩
    · obtain ⟨k, hk, hik⟩ := mem_biUnion.mp (hpart ▸ hi)
      have hk5 := mem_range.mp hk; interval_cases k
      · simp only [hE0, mem_insert, mem_singleton] at hik
        rcases hik with rfl | rfl
        · exact ⟨10, by simp, by simpa using hua0⟩
        · exact ⟨50, by simp, by simpa using hub0⟩
      · have h : i = i1 := mem_singleton.mp (hE1 ▸ hik)
        exact ⟨12, by simp, by simpa [h] using hui1⟩
      · have h : i = i2 := mem_singleton.mp (hE2 ▸ hik)
        exact ⟨24, by simp, by simpa [h] using hui2⟩
      · have h : i = i3 := mem_singleton.mp (hE3 ▸ hik)
        exact ⟨36, by simp, by simpa [h] using hui3⟩
      · have h : i = i4 := mem_singleton.mp (hE4 ▸ hik)
        exact ⟨48, by simp, by simpa [h] using hui4⟩
    · fin_cases ht
      · exact ⟨a0, ha0, by simpa using hua0⟩
      · exact ⟨i1, hi1, by simpa using hui1⟩
      · exact ⟨i2, hi2, by simpa using hui2⟩
      · exact ⟨i3, hi3, by simpa using hui3⟩
      · exact ⟨i4, hi4, by simpa using hui4⟩
      · exact ⟨b0, hb0, by simpa using hub0⟩
  · have hwpm := hsingle_pm 1 le_rfl (by norm_num) hc1
    have hwn : ‖Φ 0‖ = 1 := by rcases hwpm with h | h <;> simp [h]
    obtain ⟨a0, ha0, b0, hb0, hE0, hua0, hub0⟩ := hfib2 0 (by norm_num) hc0 hwn
    obtain ⟨i1, hi1, hE1, hui1⟩ := hfib1 1 (by norm_num) hc1 hwn
    obtain ⟨a2, ha2, b2, hb2, hE2, hua2, hub2⟩ := hfib2 2 (by norm_num) hc2 hwn
    obtain ⟨a3, ha3, b3, hb3, hE3, hua3, hub3⟩ := hfib2 3 (by norm_num) (h23.symm.trans hc2) hwn
    obtain ⟨i4, hi4, hE4, hui4⟩ := hfib1 4 (by norm_num) (h14.symm.trans hc1) hwn
    refine ⟨Φ 0, {10, 12, 14, 26, 34, 46, 48, 50}, hwpm, Or.inr ⟨hIc, Or.inl rfl⟩,
      fun i hi => ?_, fun t ht => ?_⟩
    · obtain ⟨k, hk, hik⟩ := mem_biUnion.mp (hpart ▸ hi)
      have hk5 := mem_range.mp hk; interval_cases k
      · simp only [hE0, mem_insert, mem_singleton] at hik
        exact hik.elim (fun h => ⟨10, by simp, by simpa [h] using hua0⟩)
          (fun h => ⟨50, by simp, by simpa [h] using hub0⟩)
      · have h : i = i1 := mem_singleton.mp (hE1 ▸ hik)
        exact ⟨12, by simp, by simpa [h] using hui1⟩
      · simp only [hE2, mem_insert, mem_singleton] at hik
        exact hik.elim (fun h => ⟨34, by simp, by simpa [h] using hua2⟩)
          (fun h => ⟨14, by simp, by simpa [h] using hub2⟩)
      · simp only [hE3, mem_insert, mem_singleton] at hik
        exact hik.elim (fun h => ⟨46, by simp, by simpa [h] using hua3⟩)
          (fun h => ⟨26, by simp, by simpa [h] using hub3⟩)
      · have h : i = i4 := mem_singleton.mp (hE4 ▸ hik)
        exact ⟨48, by simp, by simpa [h] using hui4⟩
    · fin_cases ht
      · exact ⟨a0, ha0, by simpa using hua0⟩
      · exact ⟨i1, hi1, by simpa using hui1⟩
      · exact ⟨b2, hb2, by simpa using hub2⟩
      · exact ⟨b3, hb3, by simpa using hub3⟩
      · exact ⟨a2, ha2, by simpa using hua2⟩
      · exact ⟨a3, ha3, by simpa using hua3⟩
      · exact ⟨i4, hi4, by simpa using hui4⟩
      · exact ⟨b0, hb0, by simpa using hub0⟩
  · have hwpm := hsingle_pm 2 (by norm_num) (by norm_num) hc2
    have hwn : ‖Φ 0‖ = 1 := by rcases hwpm with h | h <;> simp [h]
    obtain ⟨a0, ha0, b0, hb0, hE0, hua0, hub0⟩ := hfib2 0 (by norm_num) hc0 hwn
    obtain ⟨a1, ha1, b1, hb1, hE1, hua1, hub1⟩ := hfib2 1 (by norm_num) hc1 hwn
    obtain ⟨i2, hi2, hE2, hui2⟩ := hfib1 2 (by norm_num) hc2 hwn
    obtain ⟨i3, hi3, hE3, hui3⟩ := hfib1 3 (by norm_num) (h23.symm.trans hc2) hwn
    obtain ⟨a4, ha4, b4, hb4, hE4, hua4, hub4⟩ := hfib2 4 (by norm_num) (h14.symm.trans hc1) hwn
    refine ⟨Φ 0, {2, 10, 22, 24, 36, 38, 50, 58}, hwpm, Or.inr ⟨hIc, Or.inr rfl⟩,
      fun i hi => ?_, fun t ht => ?_⟩
    · obtain ⟨k, hk, hik⟩ := mem_biUnion.mp (hpart ▸ hi)
      have hk5 := mem_range.mp hk; interval_cases k
      · simp only [hE0, mem_insert, mem_singleton] at hik
        exact hik.elim (fun h => ⟨10, by simp, by simpa [h] using hua0⟩)
          (fun h => ⟨50, by simp, by simpa [h] using hub0⟩)
      · simp only [hE1, mem_insert, mem_singleton] at hik
        exact hik.elim (fun h => ⟨22, by simp, by simpa [h] using hua1⟩)
          (fun h => ⟨2, by simp, by simpa [h] using hub1⟩)
      · have h : i = i2 := mem_singleton.mp (hE2 ▸ hik)
        exact ⟨24, by simp, by simpa [h] using hui2⟩
      · have h : i = i3 := mem_singleton.mp (hE3 ▸ hik)
        exact ⟨36, by simp, by simpa [h] using hui3⟩
      · simp only [hE4, mem_insert, mem_singleton] at hik
        exact hik.elim (fun h => ⟨58, by simp, by simpa [h] using hua4⟩)
          (fun h => ⟨38, by simp, by simpa [h] using hub4⟩)
    · fin_cases ht
      · exact ⟨b1, hb1, by simpa using hub1⟩
      · exact ⟨a0, ha0, by simpa using hua0⟩
      · exact ⟨a1, ha1, by simpa using hua1⟩
      · exact ⟨i2, hi2, by simpa using hui2⟩
      · exact ⟨i3, hi3, by simpa using hui3⟩
      · exact ⟨b4, hb4, by simpa using hub4⟩
      · exact ⟨b0, hb0, by simpa using hub0⟩
      · exact ⟨a4, ha4, by simpa using hua4⟩

/-- Helper constructing a quadruple `Fin 4 → ℕ` from its four entries. -/
def quad (a b c e : ℕ) : Fin 4 → ℕ :=
  fun j => match j.1 with
    | 0 => a
    | 1 => b
    | 2 => c
    | _ => e

/-- Action of an element `(refl, shift) : Bool × Fin 4` of the dihedral group `D₄` of order `8`
on a quadruple `d : Fin 4 → ℕ`. -/
def dihedralAct (g : Bool × Fin 4) (d : Fin 4 → ℕ) : Fin 4 → ℕ :=
  fun j => d (if g.1 then g.2 - j else g.2 + j)

/-- The `D₄`-orbit of a quadruple `d : Fin 4 → ℕ` under cyclic shifts and index reversal. -/
def dihedralOrbit (d : Fin 4 → ℕ) : Set (Fin 4 → ℕ) :=
  {d' | ∃ g : Bool × Fin 4, dihedralAct g d = d'}

/-- A quadruple `d : Fin 4 → ℕ` is a square support tuple of order `n` if every entry lies in
`{1, ..., 4n - 1}` with a common parity and the two opposite-pair cosine sums
`cos(π d₀/(4n)) + cos(π d₂/(4n))` and `cos(π d₁/(4n)) + cos(π d₃/(4n))` are equal and strictly
positive. -/
def IsSquareSupportTuple (n : ℕ) (d : Fin 4 → ℕ) : Prop :=
  (∀ j : Fin 4, 1 ≤ d j ∧ d j < 4 * n ∧ d j % 2 = d 0 % 2) ∧
  Real.cos (Real.pi * (d 0 : ℝ) / (4 * (n : ℝ))) +
      Real.cos (Real.pi * (d 2 : ℝ) / (4 * (n : ℝ))) =
    Real.cos (Real.pi * (d 1 : ℝ) / (4 * (n : ℝ))) +
      Real.cos (Real.pi * (d 3 : ℝ) / (4 * (n : ℝ))) ∧
  0 < Real.cos (Real.pi * (d 0 : ℝ) / (4 * (n : ℝ))) +
      Real.cos (Real.pi * (d 2 : ℝ) / (4 * (n : ℝ)))

/-- Linear in-disk condition for the four corners of a square (at `m = 4n`) or rectangle (at
`m = 2k`): `2n ≤ d_j + d_{j+1} ≤ 6n` and `|d_j - d_{j+1}| ≤ 2n` for all `j : Fin 4`. -/
def InSquareDisk (n : ℕ) (d : Fin 4 → ℕ) : Prop :=
  ∀ j : Fin 4, 2 * n ≤ d j + d (j + 1) ∧ d j + d (j + 1) ≤ 6 * n ∧
    d j ≤ d (j + 1) + 2 * n ∧ d (j + 1) ≤ d j + 2 * n

/-- Orthogonal pair-matching square support tuples of type `2⁴`: equal-parity entries in
`{1, ..., 4n - 1}` with `{d₀, d₂} = {d₁, d₃}` and `d₀ + d₂ < 4n`. -/
def IsOrthogonalTuple (n : ℕ) (d : Fin 4 → ℕ) : Prop :=
  1 ≤ d 0 ∧ 1 ≤ d 2 ∧ d 0 % 2 = d 2 % 2 ∧ d 0 + d 2 < 4 * n ∧
  ((d 0 = d 1 ∧ d 2 = d 3) ∨ (d 0 = d 3 ∧ d 2 = d 1))

/-- One-parameter trigonal `3 + 3 + 2` square support tuples (present when `3 ∣ n`, `n = 3q`):
for each even `t` with `2 ≤ t ≤ 2q - 2`, the three eight-element `D₄`-orbits generated by
`(t, 4q - t, 6q, 4q + t)`, `(4q - t, t, 6q, 8q - t)`, and `(4q + t, t, 6q, 8q + t)`. -/
def IsTrigonalTuple (n : ℕ) (d : Fin 4 → ℕ) : Prop :=
  ∃ q t : ℕ, n = 3 * q ∧ t % 2 = 0 ∧ 2 ≤ t ∧ t + 2 ≤ 2 * q ∧
    (d ∈ dihedralOrbit (quad t (4 * q - t) (6 * q) (4 * q + t)) ∨
     d ∈ dihedralOrbit (quad (4 * q - t) t (6 * q) (8 * q - t)) ∨
     d ∈ dihedralOrbit (quad (4 * q + t) t (6 * q) (8 * q + t)))

/-- The four primitive all-even in-disk pentagonal-trigonal square support generators at
`n = 15` (`4n = 60`). -/
def sporadicPentInDisk : List (Fin 4 → ℕ) :=
  [quad 12 20 30 24, quad 12 20 36 30, quad 12 24 40 30, quad 8 24 40 28]

/-- The five primitive all-even exterior pentagonal-trigonal square support generators at
`n = 15` (`4n = 60`). -/
def sporadicPentExt : List (Fin 4 → ℕ) :=
  [quad 4 12 20 16, quad 4 12 44 40, quad 4 16 48 40, quad 8 20 32 24, quad 8 20 36 28]

/-- The three primitive all-even exterior heptagonal-trigonal square support generators at
`n = 21` (`4n = 84`), arising from `cos(π/7) - cos(2π/7) + cos(3π/7) = cos(π/3)`. -/
def sporadicHeptExt : List (Fin 4 → ℕ) :=
  [quad 12 24 36 28, quad 12 24 56 48, quad 12 28 60 48]

/-- In-disk pentagonal-trigonal sporadic square support tuples of order `n` (`15 ∣ n`, `32`
tuples across `4` chiral `D₄`-orbits). -/
def IsPentInDiskTuple (n : ℕ) (d : Fin 4 → ℕ) : Prop :=
  15 ∣ n ∧ ∃ g ∈ sporadicPentInDisk, d ∈ dihedralOrbit (fun j => n / 15 * g j)

/-- Exterior pentagonal-trigonal sporadic square support tuples of order `n` (`15 ∣ n`, `40`
tuples across `5` chiral `D₄`-orbits). -/
def IsPentExtTuple (n : ℕ) (d : Fin 4 → ℕ) : Prop :=
  15 ∣ n ∧ ∃ g ∈ sporadicPentExt, d ∈ dihedralOrbit (fun j => n / 15 * g j)

/-- Exterior heptagonal-trigonal sporadic square support tuples of order `n` (`21 ∣ n`, `24`
tuples across `3` chiral `D₄`-orbits, all strictly outside the unit disk). -/
def IsHeptExtTuple (n : ℕ) (d : Fin 4 → ℕ) : Prop :=
  21 ∣ n ∧ ∃ h ∈ sporadicHeptExt, d ∈ dihedralOrbit (fun j => n / 21 * h j)

private lemma quad_0 (a b c e : ℕ) : quad a b c e 0 = a := rfl
private lemma quad_1 (a b c e : ℕ) : quad a b c e 1 = b := rfl
private lemma quad_2 (a b c e : ℕ) : quad a b c e 2 = c := rfl
private lemma quad_3 (a b c e : ℕ) : quad a b c e 3 = e := rfl

private lemma dihedralOrbit_refl (d : Fin 4 → ℕ) : d ∈ dihedralOrbit d :=
  ⟨(false, 0), funext fun j => by simp [dihedralAct]⟩

private lemma dihedralAct_comp (g₁ g₂ : Bool × Fin 4) (d : Fin 4 → ℕ) :
    ∃ g₃ : Bool × Fin 4, dihedralAct g₁ (dihedralAct g₂ d) = dihedralAct g₃ d := by
  refine ⟨(xor g₁.1 g₂.1, if g₂.1 then g₂.2 - g₁.2 else g₂.2 + g₁.2), funext fun j => ?_⟩
  rcases g₁ with ⟨b₁, s₁⟩; rcases g₂ with ⟨b₂, s₂⟩
  cases b₁ <;> cases b₂ <;> fin_cases s₁ <;> fin_cases s₂ <;> fin_cases j <;> rfl

private lemma dihedralOrbit_trans {d₁ d₂ d₃ : Fin 4 → ℕ}
    (h12 : d₁ ∈ dihedralOrbit d₂) (h23 : d₂ ∈ dihedralOrbit d₃) : d₁ ∈ dihedralOrbit d₃ := by
  obtain ⟨g₁, rfl⟩ := h12; obtain ⟨g₂, rfl⟩ := h23
  obtain ⟨g₃, hg₃⟩ := dihedralAct_comp g₁ g₂ d₃
  exact ⟨g₃, hg₃.symm⟩

private lemma dihedralOrbit_symm {d₁ d₂ : Fin 4 → ℕ}
    (h : d₁ ∈ dihedralOrbit d₂) : d₂ ∈ dihedralOrbit d₁ := by
  obtain ⟨⟨b, s⟩, rfl⟩ := h
  refine ⟨(b, if b then s else -s), funext fun j => ?_⟩
  cases b <;> dsimp [dihedralAct] <;> congr 1 <;> abel

private lemma dihedralOrbit_scale (k : ℕ) {g₁ g₂ : Fin 4 → ℕ}
    (h : g₁ ∈ dihedralOrbit g₂) :
    (fun j => k * g₁ j) ∈ dihedralOrbit (fun j => k * g₂ j) := by
  obtain ⟨s, rfl⟩ := h; exact ⟨s, rfl⟩

private lemma dihedralOrbit_card_eight {d : Fin 4 → ℕ}
    (hinj : ∀ i j : Fin 4, d i = d j → i = j) :
    (dihedralOrbit d).ncard = 8 := by
  have himg : dihedralOrbit d = Set.range (fun g : Bool × Fin 4 => dihedralAct g d) := rfl
  rw [himg, Set.ncard_range_of_injective]
  · simp
  · rintro ⟨b₁, s₁⟩ ⟨b₂, s₂⟩ heq
    have h0 := hinj _ _ (congr_fun heq 0)
    have h1 := hinj _ _ (congr_fun heq 1)
    cases b₁ <;> cases b₂ <;> dsimp [dihedralAct] at h0 h1 <;>
      simp only [add_zero, sub_zero] at h0
    · exact Prod.ext rfl h0
    · subst h0
      have : (1 : Fin 4) = -1 := add_left_cancel (h1.trans (sub_eq_add_neg s₁ 1))
      exact absurd (congr_arg Fin.val this) (by norm_num)
    · subst h0
      have : (-1 : Fin 4) = 1 := add_left_cancel ((sub_eq_add_neg s₁ 1).symm.trans h1)
      exact absurd (congr_arg Fin.val this) (by norm_num)
    · exact Prod.ext rfl h0

private lemma dihedralOrbit_disjoint_of_not_mem {d₁ d₂ : Fin 4 → ℕ}
    (h : d₁ ∉ dihedralOrbit d₂) : Disjoint (dihedralOrbit d₁) (dihedralOrbit d₂) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ => h (dihedralOrbit_trans (dihedralOrbit_symm hx₁) hx₂)

private lemma dihedralOrbit_not_mem_of_range {d₁ d₂ : Fin 4 → ℕ} {x : ℕ}
    (hx : x = d₁ 0 ∨ x = d₁ 1 ∨ x = d₁ 2 ∨ x = d₁ 3)
    (hno : x ≠ d₂ 0 ∧ x ≠ d₂ 1 ∧ x ≠ d₂ 2 ∧ x ≠ d₂ 3) :
    d₁ ∉ dihedralOrbit d₂ := by
  rintro ⟨g, hg⟩
  have hmem : ∀ j : Fin 4, d₁ j = d₂ 0 ∨ d₁ j = d₂ 1 ∨ d₁ j = d₂ 2 ∨ d₁ j = d₂ 3 := fun j => by
    rw [← hg]; dsimp [dihedralAct]
    generalize (if g.1 then g.2 - j else g.2 + j) = k
    fin_cases k <;> simp
  rcases hx with rfl | rfl | rfl | rfl
  · rcases hmem 0 with h | h | h | h <;> exact absurd h (by tauto)
  · rcases hmem 1 with h | h | h | h <;> exact absurd h (by tauto)
  · rcases hmem 2 with h | h | h | h <;> exact absurd h (by tauto)
  · rcases hmem 3 with h | h | h | h <;> exact absurd h (by tauto)

private lemma dihedralAct_support {n : ℕ} {d : Fin 4 → ℕ} (g : Bool × Fin 4)
    (h : IsSquareSupportTuple n d) : IsSquareSupportTuple n (dihedralAct g d) := by
  obtain ⟨hb, heq, hpos⟩ := h
  refine ⟨fun j => ⟨(hb _).1, (hb _).2.1, (hb _).2.2.trans (hb _).2.2.symm⟩, ?_, ?_⟩
  · rcases g with ⟨b, s⟩; cases b <;> fin_cases s <;> dsimp [dihedralAct] <;> linarith
  · rcases g with ⟨b, s⟩; cases b <;> fin_cases s <;> dsimp [dihedralAct] <;> linarith

private lemma dihedralAct_inDisk {n : ℕ} {d : Fin 4 → ℕ} (g : Bool × Fin 4)
    (h : InSquareDisk n d) : InSquareDisk n (dihedralAct g d) := by
  intro j; rcases g with ⟨b, s⟩
  cases b
  · simpa [dihedralAct, add_assoc] using h (s + j)
  · have hj := h (s - j - 1)
    have h1 : s - j - 1 + 1 = s - j := by abel
    have h2 : s - (j + 1) = s - j - 1 := by abel
    rw [h1] at hj
    simp only [dihedralAct, ↓reduceIte, h2]
    exact ⟨by omega, by omega, hj.2.2.2, hj.2.2.1⟩

private lemma cos_pi_div_inj {m a b : ℕ} (hm : 0 < m) (ha : a ≤ m) (hb : b ≤ m)
    (h : cos (rp * (a : ℝ) / (m : ℝ)) = cos (rp * (b : ℝ) / (m : ℝ))) : a = b := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmem : ∀ x : ℕ, x ≤ m → rp * (x : ℝ) / (m : ℝ) ∈ Set.Icc 0 rp := fun x hx =>
    ⟨by positivity, (div_le_iff₀ hm').mpr (by
      simpa using mul_le_mul_of_nonneg_left (show (x : ℝ) ≤ m by exact_mod_cast hx) pi_pos.le)⟩
  have heq := strictAntiOn_cos.injOn (hmem a ha) (hmem b hb) h
  have h0 : rp * (a : ℝ) = rp * (b : ℝ) := by
    have := (div_eq_iff hm'.ne').mp heq
    rwa [div_mul_cancel₀ _ hm'.ne'] at this
  exact_mod_cast mul_left_cancel₀ pi_pos.ne' h0

private lemma cos_pi_sub_div {m a : ℕ} (hm : 0 < m) (ha : a ≤ m) :
    cos (rp * ((m - a : ℕ) : ℝ) / (m : ℝ)) = -cos (rp * (a : ℝ) / (m : ℝ)) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub ha, show rp * ((m : ℝ) - (a : ℝ)) / (m : ℝ) = rp - rp * (a : ℝ) / (m : ℝ) by
    field_simp, cos_pi_sub]

private lemma cos_add_pos_iff {m a b : ℕ} (hm : 0 < m) (ha : a ≤ m) (hb : b ≤ m) :
    0 < cos (rp * (a : ℝ) / (m : ℝ)) + cos (rp * (b : ℝ) / (m : ℝ)) ↔ a + b < m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmem : ∀ x : ℕ, x ≤ m → rp * (x : ℝ) / (m : ℝ) ∈ Set.Icc 0 rp := fun x hx =>
    ⟨by positivity, (div_le_iff₀ hm').mpr (by
      simpa using mul_le_mul_of_nonneg_left (show (x : ℝ) ≤ m by exact_mod_cast hx) pi_pos.le)⟩
  have hsub := cos_pi_sub_div hm hb
  have hiff : cos (rp * ((m - b : ℕ) : ℝ) / (m : ℝ)) < cos (rp * (a : ℝ) / (m : ℝ)) ↔
      a < m - b := by
    rw [strictAntiOn_cos.lt_iff_gt (hmem (m - b) (by omega)) (hmem a ha)]
    refine ⟨fun h => ?_, fun h => (div_lt_div_iff_of_pos_right hm').mpr
      (mul_lt_mul_of_pos_left (by exact_mod_cast h) pi_pos)⟩
    have h1 := (div_lt_div_iff_of_pos_right hm').mp h
    have h2 : (a : ℝ) < ((m - b : ℕ) : ℝ) := lt_of_mul_lt_mul_left h1 pi_pos.le
    exact_mod_cast h2
  rw [hsub] at hiff
  exact ⟨fun h => by have := hiff.mp (by linarith); omega,
    fun h => by have := hiff.mpr (by omega); linarith⟩

private lemma four_set_rem {a' : Fin 4 → ℕ} (hne : ∀ i j : Fin 4, i ≠ j → a' i ≠ a' j)
    {u₀ u₁ u₂ u₃ : ℕ} (h02 : a' 0 = u₀ ∧ a' 2 = u₁ ∨ a' 0 = u₁ ∧ a' 2 = u₀)
    (m1 : a' 1 = u₀ ∨ a' 1 = u₁ ∨ a' 1 = u₂ ∨ a' 1 = u₃)
    (m3 : a' 3 = u₀ ∨ a' 3 = u₁ ∨ a' 3 = u₂ ∨ a' 3 = u₃) :
    (a' 1 = u₂ ∧ a' 3 = u₃) ∨ (a' 1 = u₃ ∧ a' 3 = u₂) := by
  have fn : ∀ i j : Fin 4, i.1 ≠ j.1 → i ≠ j := fun _ _ h e => h (congr_arg Fin.val e)
  have n10 := hne 1 0 (fn _ _ (by norm_num)); have n12 := hne 1 2 (fn _ _ (by norm_num))
  have n30 := hne 3 0 (fn _ _ (by norm_num)); have n32 := hne 3 2 (fn _ _ (by norm_num))
  have n13 := hne 1 3 (fn _ _ (by norm_num))
  rcases h02 with ⟨e0, e2⟩ | ⟨e0, e2⟩
  · have m1' : a' 1 = u₂ ∨ a' 1 = u₃ := by
      rcases m1 with f | f | f | f
      · exact absurd (f.trans e0.symm) n10
      · exact absurd (f.trans e2.symm) n12
      · exact Or.inl f
      · exact Or.inr f
    have m3' : a' 3 = u₂ ∨ a' 3 = u₃ := by
      rcases m3 with f | f | f | f
      · exact absurd (f.trans e0.symm) n30
      · exact absurd (f.trans e2.symm) n32
      · exact Or.inl f
      · exact Or.inr f
    rcases m1' with f1 | f1 <;> rcases m3' with f3 | f3
    · exact absurd (f1.trans f3.symm) n13
    · exact Or.inl ⟨f1, f3⟩
    · exact Or.inr ⟨f1, f3⟩
    · exact absurd (f1.trans f3.symm) n13
  · have m1' : a' 1 = u₂ ∨ a' 1 = u₃ := by
      rcases m1 with f | f | f | f
      · exact absurd (f.trans e2.symm) n12
      · exact absurd (f.trans e0.symm) n10
      · exact Or.inl f
      · exact Or.inr f
    have m3' : a' 3 = u₂ ∨ a' 3 = u₃ := by
      rcases m3 with f | f | f | f
      · exact absurd (f.trans e2.symm) n32
      · exact absurd (f.trans e0.symm) n30
      · exact Or.inl f
      · exact Or.inr f
    rcases m1' with f1 | f1 <;> rcases m3' with f3 | f3
    · exact absurd (f1.trans f3.symm) n13
    · exact Or.inl ⟨f1, f3⟩
    · exact Or.inr ⟨f1, f3⟩
    · exact absurd (f1.trans f3.symm) n13

private lemma four_set_mk_orbit {N : ℕ} {d a : Fin 4 → ℕ}
    (ha0 : a 0 = d 0) (ha1 : d 1 = N - a 1) (ha2 : a 2 = d 2) (ha3 : d 3 = N - a 3)
    {u₀ u₁ u₂ u₃ : ℕ}
    (h02 : (a 0 = u₀ ∧ a 2 = u₁) ∨ (a 0 = u₁ ∧ a 2 = u₀))
    (h13 : (a 1 = u₂ ∧ a 3 = u₃) ∨ (a 1 = u₃ ∧ a 3 = u₂)) :
    d ∈ dihedralOrbit (quad u₀ (N - u₂) u₁ (N - u₃)) := by
  have hq : ∀ c0 c1 c2 c3 : ℕ, d 0 = c0 → d 1 = c1 → d 2 = c2 → d 3 = c3 →
      d = quad c0 c1 c2 c3 := fun _ _ _ _ e0 e1 e2 e3 =>
    funext fun j => by fin_cases j <;> simp [quad, e0, e1, e2, e3]
  rcases h02 with ⟨e0, e2⟩ | ⟨e0, e2⟩ <;> rcases h13 with ⟨e1, e3⟩ | ⟨e1, e3⟩
  · rw [hq u₀ (N - u₂) u₁ (N - u₃) (ha0.symm.trans e0) (e1 ▸ ha1) (ha2.symm.trans e2) (e3 ▸ ha3)]
    exact ⟨(false, 0), funext fun j => by fin_cases j <;> rfl⟩
  · rw [hq u₀ (N - u₃) u₁ (N - u₂) (ha0.symm.trans e0) (e1 ▸ ha1) (ha2.symm.trans e2) (e3 ▸ ha3)]
    exact ⟨(true, 0), funext fun j => by fin_cases j <;> rfl⟩
  · rw [hq u₁ (N - u₂) u₀ (N - u₃) (ha0.symm.trans e0) (e1 ▸ ha1) (ha2.symm.trans e2) (e3 ▸ ha3)]
    exact ⟨(true, 2), funext fun j => by fin_cases j <;> rfl⟩
  · rw [hq u₁ (N - u₃) u₀ (N - u₂) (ha0.symm.trans e0) (e1 ▸ ha1) (ha2.symm.trans e2) (e3 ▸ ha3)]
    exact ⟨(false, 2), funext fun j => by fin_cases j <;> rfl⟩

private lemma four_set_to_orbits_pos {N : ℕ} {d a : Fin 4 → ℕ} {y₀ y₁ y₂ y₃ : ℕ}
    (ha0 : a 0 = d 0) (ha1 : d 1 = N - a 1) (ha2 : a 2 = d 2) (ha3 : d 3 = N - a 3)
    (hord : 0 < y₀ ∧ y₀ < y₁ ∧ y₁ < y₂ ∧ y₂ < y₃ ∧ y₃ < N)
    (hsum1 : N < y₁ + y₂) (hpos0 : a 0 + a 2 < N)
    (hs : ({a 0, a 1, a 2, a 3} : Finset ℕ) = {y₀, y₁, y₂, y₃}) :
    d ∈ dihedralOrbit (quad y₀ (N - y₂) y₁ (N - y₃)) ∨
    d ∈ dihedralOrbit (quad y₀ (N - y₁) y₂ (N - y₃)) ∨
    d ∈ dihedralOrbit (quad y₀ (N - y₁) y₃ (N - y₂)) := by
  have hcard : ({a 0, a 1, a 2, a 3} : Finset ℕ).card = 4 := by
    rw [hs, card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
      card_insert_of_notMem (by simp; omega), card_singleton]
  have hne : ∀ i j : Fin 4, i ≠ j → a i ≠ a j := fun i j hij heq => by
    have himg : univ.image a = {a 0, a 1, a 2, a 3} := by
      ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      exact ⟨fun ⟨k, hk⟩ => by fin_cases k <;> simp [← hk], fun h => by
        rcases h with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩⟩
    have hsub : univ.image a ⊆ (univ.erase i).image a := fun x hx => by
      obtain ⟨k, _, rfl⟩ := mem_image.mp hx
      by_cases hki : k = i
      · exact mem_image.mpr ⟨j, mem_erase.mpr ⟨hij.symm, mem_univ _⟩, hki ▸ heq.symm⟩
      · exact mem_image.mpr ⟨k, mem_erase.mpr ⟨hki, mem_univ _⟩, rfl⟩
    have hc3 := (card_le_card hsub).trans card_image_le
    rw [himg, hcard, card_erase_of_mem (mem_univ i)] at hc3; simp at hc3
  have hm : ∀ j : Fin 4, a j = y₀ ∨ a j = y₁ ∨ a j = y₂ ∨ a j = y₃ := fun j => by
    have : a j ∈ ({y₀, y₁, y₂, y₃} : Finset ℕ) := by rw [← hs]; fin_cases j <;> simp
    simpa using this
  have h02 : a 0 ≠ a 2 := hne 0 2 (fun e => by have := congr_arg Fin.val e; norm_num at this)
  have h0y : a 0 = y₀ ∨ a 2 = y₀ := by
    by_contra h
    have h3 : y₁ + y₂ ≤ a 0 + a 2 := by
      rcases hm 0 with e0 | e0 | e0 | e0 <;> rcases hm 2 with e2 | e2 | e2 | e2 <;> omega
    omega
  have hrem : (a 0 = y₀ ∧ a 2 = y₁) ∨ (a 0 = y₁ ∧ a 2 = y₀) ∨
      (a 0 = y₀ ∧ a 2 = y₂) ∨ (a 0 = y₂ ∧ a 2 = y₀) ∨
      (a 0 = y₀ ∧ a 2 = y₃) ∨ (a 0 = y₃ ∧ a 2 = y₀) := by
    rcases h0y with e0 | e2
    · rcases hm 2 with e2 | e2 | e2 | e2
      · exact absurd (e0.trans e2.symm) h02
      · exact Or.inl ⟨e0, e2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨e0, e2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0, e2⟩))))
    · rcases hm 0 with e0 | e0 | e0 | e0
      · exact absurd (e0.trans e2.symm) h02
      · exact Or.inr (Or.inl ⟨e0, e2⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e0, e2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e0, e2⟩))))
  have sw2 : ∀ {p q r t : Prop}, p ∨ q ∨ r ∨ t → p ∨ r ∨ q ∨ t :=
    fun h => h.elim Or.inl fun h => h.elim (fun x => Or.inr (Or.inr (Or.inl x)))
      fun h => h.elim (fun x => Or.inr (Or.inl x)) (fun x => Or.inr (Or.inr (Or.inr x)))
  have sw3 : ∀ {p q r t : Prop}, p ∨ q ∨ r ∨ t → p ∨ t ∨ q ∨ r :=
    fun h => h.elim Or.inl fun h => h.elim (fun x => Or.inr (Or.inr (Or.inl x)))
      fun h => h.elim (fun x => Or.inr (Or.inr (Or.inr x))) (fun x => Or.inr (Or.inl x))
  rcases hrem with h | h | h | h | h | h
  · exact Or.inl (four_set_mk_orbit ha0 ha1 ha2 ha3 (Or.inl h)
      (four_set_rem hne (Or.inl h) (hm 1) (hm 3)))
  · exact Or.inl (four_set_mk_orbit ha0 ha1 ha2 ha3 (Or.inr h)
      (four_set_rem hne (Or.inr h) (hm 1) (hm 3)))
  · exact Or.inr (Or.inl (four_set_mk_orbit ha0 ha1 ha2 ha3 (Or.inl h)
      (four_set_rem hne (Or.inl h) (sw2 (hm 1)) (sw2 (hm 3)))))
  · exact Or.inr (Or.inl (four_set_mk_orbit ha0 ha1 ha2 ha3 (Or.inr h)
      (four_set_rem hne (Or.inr h) (sw2 (hm 1)) (sw2 (hm 3)))))
  · exact Or.inr (Or.inr (four_set_mk_orbit ha0 ha1 ha2 ha3 (Or.inl h)
      (four_set_rem hne (Or.inl h) (sw3 (hm 1)) (sw3 (hm 3)))))
  · exact Or.inr (Or.inr (four_set_mk_orbit ha0 ha1 ha2 ha3 (Or.inr h)
      (four_set_rem hne (Or.inr h) (sw3 (hm 1)) (sw3 (hm 3)))))

private lemma four_set_to_orbits {N : ℕ} {d a : Fin 4 → ℕ} {y₀ y₁ y₂ y₃ : ℕ}
    (ha0 : a 0 = d 0) (ha1 : d 1 = N - a 1) (ha2 : a 2 = d 2) (ha3 : d 3 = N - a 3)
    (hord : 0 < y₀ ∧ y₀ < y₁ ∧ y₁ < y₂ ∧ y₂ < y₃ ∧ y₃ < N)
    (_hsum0 : y₀ + y₃ < N) (hsum1 : N < y₁ + y₂)
    (hpos0 : a 0 + a 2 < N) (hpos1 : N < a 1 + a 3)
    (hset : ({a 0, a 1, a 2, a 3} : Finset ℕ) = {y₀, y₁, y₂, y₃} ∨
      ({a 0, a 1, a 2, a 3} : Finset ℕ) = {N - y₃, N - y₂, N - y₁, N - y₀}) :
    d ∈ dihedralOrbit (quad y₀ (N - y₂) y₁ (N - y₃)) ∨
    d ∈ dihedralOrbit (quad y₀ (N - y₁) y₂ (N - y₃)) ∨
    d ∈ dihedralOrbit (quad y₀ (N - y₁) y₃ (N - y₂)) := by
  rcases hset with hs | hs
  · exact four_set_to_orbits_pos ha0 ha1 ha2 ha3 hord hsum1 hpos0 hs
  · let d' : Fin 4 → ℕ := fun j => d (j + 1)
    let a' : Fin 4 → ℕ := fun j => N - a (j + 1)
    have hsub : ∀ x : ℕ, x < N → N - (N - x) = x := fun _ _ => by omega
    have hbd_a : ∀ j : Fin 4, a j < N := fun j => by
      have : a j ∈ ({N - y₃, N - y₂, N - y₁, N - y₀} : Finset ℕ) := by
        rw [← hs]; fin_cases j <;> simp
      simp only [mem_insert, mem_singleton] at this; omega
    have hs' : ({a' 0, a' 1, a' 2, a' 3} : Finset ℕ) = {y₀, y₁, y₂, y₃} := by
      have himg : ({a 0, a 1, a 2, a 3} : Finset ℕ).image (fun x => N - x) =
          {a' 0, a' 1, a' 2, a' 3} := by
        simp only [image_insert, image_singleton]
        change ({N - a 0, N - a 1, N - a 2, N - a 3} : Finset ℕ) =
          {N - a 1, N - a 2, N - a 3, N - a 0}
        ext x; simp only [mem_insert, mem_singleton]; tauto
      rw [← himg, hs]
      simp only [image_insert, image_singleton, hsub y₀ (by omega), hsub y₁ (by omega),
        hsub y₂ (by omega), hsub y₃ (by omega)]
      ext x; simp only [mem_insert, mem_singleton]; tauto
    have hb0 := hbd_a 0; have hb1 := hbd_a 1; have hb2 := hbd_a 2; have hb3 := hbd_a 3
    have hd' : d ∈ dihedralOrbit d' := ⟨(false, 3), funext fun j => by fin_cases j <;> rfl⟩
    have horb' := four_set_to_orbits_pos (d := d') (a := a')
      (show a' 0 = d' 0 from ha1.symm)
      (show d' 1 = N - a' 1 by dsimp [a', d']; rw [← ha2]; omega)
      (show a' 2 = d' 2 from ha3.symm)
      (show d' 3 = N - a' 3 by dsimp [a', d']; rw [← ha0]; omega)
      hord hsum1 (show a' 0 + a' 2 < N by dsimp [a']; omega) hs'
    exact horb'.imp (dihedralOrbit_trans hd')
      (fun h => h.imp (dihedralOrbit_trans hd') (dihedralOrbit_trans hd'))

private lemma sporadic_set_extract {n M c₀ c₁ c₂ c₃ : ℕ} {a : Fin 4 → ℕ}
    (hn : 1 ≤ n) (hM : 0 < M) (hModd : M % 2 = 1)
    (ha : ∀ j : Fin 4, 1 ≤ a j ∧ a j < 4 * n)
    (hord : 0 < c₀ ∧ c₀ < c₁ ∧ c₁ < c₂ ∧ c₂ < c₃ ∧ c₃ < 2 * M)
    (hcop : Nat.gcd c₀ (Nat.gcd c₁ (Nat.gcd c₂ (Nat.gcd c₃ M))) = 1)
    (h1 : ∀ p : Fin 4 × Bool, a p.1 ≠ 2 * n →
      ∃ s ∈ ({c₀, c₁, c₂, c₃, 4 * M - c₃, 4 * M - c₂, 4 * M - c₁, 4 * M - c₀} : Finset ℕ),
        root (8 * n) (if p.2 then -(a p.1 : ℤ) else (a p.1 : ℤ)) = root (4 * M) (s : ℤ))
    (h2 : ∀ s ∈ ({c₀, c₁, c₂, c₃} : Finset ℕ), s ≠ M →
      ∃ p : Fin 4 × Bool, a p.1 ≠ 2 * n ∧
        root (8 * n) (if p.2 then -(a p.1 : ℤ) else (a p.1 : ℤ)) = root (4 * M) (s : ℤ))
    (hmid : c₀ = M ∨ c₁ = M ∨ c₂ = M ∨ c₃ = M → ∃ j₀, a j₀ = 2 * n) :
    M ∣ n ∧ ({a 0, a 1, a 2, a 3} : Finset ℕ) =
      {n / M * (2 * c₀), n / M * (2 * c₁), n / M * (2 * c₂), n / M * (2 * c₃)} := by
  have heq_mul : ∀ (j : Fin 4) (b : Bool) (s : ℕ), s < 4 * M →
      root (8 * n) (if b then -(a j : ℤ) else (a j : ℤ)) = root (4 * M) (s : ℤ) →
      (s < 2 * M ∧ b = false ∧ M * a j = 2 * n * s) ∨
      (2 * M < s ∧ b = true ∧ M * a j = 2 * n * (4 * M - s)) := by
    intro j b s hs hr
    have hr' : root (8 * n * M) ((if b then -(a j : ℤ) else (a j : ℤ)) * (M : ℤ)) =
        root (8 * n * M) ((2 * n : ℕ) * (s : ℤ)) := by
      rw [root_mul_right hM.ne', hr, show 8 * n * M = (2 * n) * (4 * M) by ring1,
        root_mul_left (by omega : 2 * n ≠ 0)]
    obtain ⟨q, hq⟩ := (root_eq_iff (by positivity) _ _).mp hr'
    have hjb := ha j
    have hajM : (a j : ℤ) * (M : ℤ) < 4 * (n : ℤ) * (M : ℤ) :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hjb.2) (by exact_mod_cast hM)
    have hajp : 0 < (a j : ℤ) * (M : ℤ) :=
      mul_pos (by exact_mod_cast (show 0 < a j by omega)) (by exact_mod_cast hM)
    have hns : 2 * (n : ℤ) * (s : ℤ) < 8 * (n : ℤ) * (M : ℤ) := by
      have := mul_lt_mul_of_pos_left (show (s : ℤ) < 4 * M by exact_mod_cast hs)
        (show (0 : ℤ) < 2 * n by omega)
      linarith
    have hnsp : 0 ≤ 2 * (n : ℤ) * (s : ℤ) := by positivity
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.cast_mul, cast_ofNat] at hq
    · have hq0 : q = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := mul_le_mul_of_nonneg_left (show q ≤ -1 by omega)
            (show (0 : ℤ) ≤ 8 * n * M by positivity)
          linarith
        · have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ q by omega)
            (show (0 : ℤ) ≤ 8 * n * M by positivity)
          linarith
      rw [hq0, mul_zero] at hq
      have hslt : (s : ℤ) < 2 * M := lt_of_mul_lt_mul_left (a := 2 * (n : ℤ))
        (by linarith) (by omega)
      exact Or.inl ⟨by exact_mod_cast hslt, rfl,
        by exact_mod_cast (show (M : ℤ) * a j = 2 * n * s by linarith)⟩
    · have hq1 : q = -1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := mul_le_mul_of_nonneg_left (show q ≤ -2 by omega)
            (show (0 : ℤ) ≤ 8 * n * M by positivity)
          linarith
        · have := mul_le_mul_of_nonneg_left (show (0 : ℤ) ≤ q by omega)
            (show (0 : ℤ) ≤ 8 * n * M by positivity)
          linarith
      rw [hq1] at hq
      have hsgt : (2 * (M : ℤ)) < s := lt_of_mul_lt_mul_left (a := 2 * (n : ℤ))
        (by linarith) (by omega)
      have hma : (M : ℤ) * a j = 2 * n * ((4 * M - s : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega : s ≤ 4 * M)]; push_cast; linarith
      exact Or.inr ⟨by exact_mod_cast hsgt, rfl, by exact_mod_cast hma⟩
  have hmem_c : ∀ c : ℕ, c ∈ ({c₀, c₁, c₂, c₃} : Finset ℕ) →
      ∃ j : Fin 4, M * a j = 2 * n * c := fun c hc => by
    by_cases hcM : c = M
    · subst hcM
      obtain ⟨j₀, hj₀⟩ := hmid (by simpa [eq_comm] using hc)
      exact ⟨j₀, by rw [hj₀]; ring1⟩
    · obtain ⟨⟨j, b⟩, _, hr⟩ := h2 c hc hcM
      have hclt : c < 2 * M := by simp only [mem_insert, mem_singleton] at hc; omega
      rcases heq_mul j b c (by omega) hr with ⟨_, _, hm⟩ | ⟨hgt, _, _⟩
      · exact ⟨j, hm⟩
      · omega
  have hMdvd : ∀ c ∈ ({c₀, c₁, c₂, c₃} : Finset ℕ), M ∣ 2 * n * c := fun c hc => by
    obtain ⟨j, hj⟩ := hmem_c c hc; exact ⟨a j, hj.symm⟩
  have hM2n : M ∣ 2 * n := by
    have hg : M ∣ 2 * n * Nat.gcd c₀ (Nat.gcd c₁ (Nat.gcd c₂ (Nat.gcd c₃ M))) := by
      simp only [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd (hMdvd c₀ (by simp)) (Nat.dvd_gcd (hMdvd c₁ (by simp))
        (Nat.dvd_gcd (hMdvd c₂ (by simp)) (Nat.dvd_gcd (hMdvd c₃ (by simp))
          ⟨2 * n, by ring1⟩)))
    rwa [hcop, mul_one] at hg
  have hMn : M ∣ n :=
    (prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.dvd_of_dvd_mul_left hM2n
  set k := n / M
  have hnk : n = M * k := (Nat.mul_div_cancel' hMn).symm
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hnk; omega
  have hk_eq : ∀ (j : Fin 4) (c : ℕ), M * a j = 2 * n * c → a j = k * (2 * c) := fun j c h =>
    Nat.eq_of_mul_eq_mul_left hM (by rw [h, hnk]; ring1)
  have hk_ne : ∀ u v : ℕ, u ≠ v → k * (2 * u) ≠ k * (2 * v) := fun u v huv heq =>
    huv (by have := Nat.eq_of_mul_eq_mul_left hkpos heq; omega)
  refine ⟨hMn, Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
  · have hj_in : ∀ j : Fin 4, a j = k * (2 * c₀) ∨ a j = k * (2 * c₁) ∨
        a j = k * (2 * c₂) ∨ a j = k * (2 * c₃) := fun j => by
      by_cases hj : a j = 2 * n
      · have h2nM : 2 * n = k * (2 * M) := by rw [hnk]; ring1
        by_cases hMmem : c₀ = M ∨ c₁ = M ∨ c₂ = M ∨ c₃ = M
        · rcases hMmem with rfl | rfl | rfl | rfl
          · exact Or.inl (hj.trans h2nM)
          · exact Or.inr (Or.inl (hj.trans h2nM))
          · exact Or.inr (Or.inr (Or.inl (hj.trans h2nM)))
          · exact Or.inr (Or.inr (Or.inr (hj.trans h2nM)))
        · obtain ⟨j0, hj0⟩ := hmem_c c₀ (by simp); obtain ⟨j1, hj1⟩ := hmem_c c₁ (by simp)
          obtain ⟨j2, hj2⟩ := hmem_c c₂ (by simp); obtain ⟨j3, hj3⟩ := hmem_c c₃ (by simp)
          have e0 := hk_eq j0 c₀ hj0; have e1 := hk_eq j1 c₁ hj1
          have e2 := hk_eq j2 c₂ hj2; have e3 := hk_eq j3 c₃ hj3
          have hS : ({j0, j1, j2, j3} : Finset (Fin 4)).card = 4 := by
            have n01 : j0 ≠ j1 := fun h => hk_ne c₀ c₁ (by omega) (e0.symm.trans (h ▸ e1))
            have n02 : j0 ≠ j2 := fun h => hk_ne c₀ c₂ (by omega) (e0.symm.trans (h ▸ e2))
            have n03 : j0 ≠ j3 := fun h => hk_ne c₀ c₃ (by omega) (e0.symm.trans (h ▸ e3))
            have n12 : j1 ≠ j2 := fun h => hk_ne c₁ c₂ (by omega) (e1.symm.trans (h ▸ e2))
            have n13 : j1 ≠ j3 := fun h => hk_ne c₁ c₃ (by omega) (e1.symm.trans (h ▸ e3))
            have n23 : j2 ≠ j3 := fun h => hk_ne c₂ c₃ (by omega) (e2.symm.trans (h ▸ e3))
            rw [card_insert_of_notMem (by simp [n01, n02, n03]),
              card_insert_of_notMem (by simp [n12, n13]),
              card_insert_of_notMem (by simp [n23]), card_singleton]
          have huniv : ({j0, j1, j2, j3} : Finset (Fin 4)) = univ :=
            eq_of_subset_of_card_le (subset_univ _) (by simp [hS])
          have hjm : j ∈ ({j0, j1, j2, j3} : Finset (Fin 4)) := huniv ▸ mem_univ j
          simp only [mem_insert, mem_singleton] at hjm
          rcases hjm with rfl | rfl | rfl | rfl
          · exact Or.inl e0
          · exact Or.inr (Or.inl e1)
          · exact Or.inr (Or.inr (Or.inl e2))
          · exact Or.inr (Or.inr (Or.inr e3))
      · obtain ⟨s, hs, hr⟩ := h1 (j, false) hj
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hs] at hr
        · rcases heq_mul j false c₀ (by omega) hr with ⟨_, _, hm⟩ | ⟨_, hb, _⟩
          · exact Or.inl (hk_eq j c₀ hm)
          · cases hb
        · rcases heq_mul j false c₁ (by omega) hr with ⟨_, _, hm⟩ | ⟨_, hb, _⟩
          · exact Or.inr (Or.inl (hk_eq j c₁ hm))
          · cases hb
        · rcases heq_mul j false c₂ (by omega) hr with ⟨_, _, hm⟩ | ⟨_, hb, _⟩
          · exact Or.inr (Or.inr (Or.inl (hk_eq j c₂ hm)))
          · cases hb
        · rcases heq_mul j false c₃ (by omega) hr with ⟨_, _, hm⟩ | ⟨_, hb, _⟩
          · exact Or.inr (Or.inr (Or.inr (hk_eq j c₃ hm)))
          · cases hb
        all_goals
          rcases heq_mul j false _ (by omega) hr with ⟨hlt, _, _⟩ | ⟨_, hb, _⟩
          · omega
          · cases hb
    simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · exact hj_in 0
    · exact hj_in 1
    · exact hj_in 2
    · exact hj_in 3
  · simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · obtain ⟨j, hj⟩ := hmem_c c₀ (by simp); rw [← hk_eq j c₀ hj]; fin_cases j <;> simp
    · obtain ⟨j, hj⟩ := hmem_c c₁ (by simp); rw [← hk_eq j c₁ hj]; fin_cases j <;> simp
    · obtain ⟨j, hj⟩ := hmem_c c₂ (by simp); rw [← hk_eq j c₂ hj]; fin_cases j <;> simp
    · obtain ⟨j, hj⟩ := hmem_c c₃ (by simp); rw [← hk_eq j c₃ hj]; fin_cases j <;> simp

private lemma threeCycle_triple_eq {q s : ℕ} {a : Fin 4 → ℕ} {ex : Fin 4 × Bool → ℤ}
    {p₀ q₁ q₂ : Fin 4 × Bool} (hq : 0 < q) (hslt : s < 8 * q)
    (hsc : (s : ℤ) = ex p₀ % (8 * (q : ℤ)))
    (ha : ∀ j : Fin 4, 1 ≤ a j ∧ a j < 4 * (3 * q) ∧ a j % 2 = 0)
    (he1 : (24 * (q : ℤ)) ∣ ex q₁ - (ex p₀ + 8 * (q : ℤ)))
    (he2 : (24 * (q : ℤ)) ∣ ex q₂ - (ex p₀ + 16 * (q : ℤ)))
    (hfold : ∀ (z : ℤ) (j : Fin 4),
      ((24 * (q : ℤ)) ∣ ex (j, false) - z ∨ (24 * (q : ℤ)) ∣ ex (j, true) - z) →
      (a j : ℤ) = z % (24 * (q : ℤ)) ∨ (a j : ℤ) = 24 * (q : ℤ) - z % (24 * (q : ℤ))) :
    ({a p₀.1, a q₁.1, a q₂.1} : Finset ℕ) =
      {if s ≤ 4 * q then s else 8 * q - s,
       if s ≤ 4 * q then 8 * q + s else 16 * q - s,
       if s ≤ 4 * q then 8 * q - s else s} := by
  have hk : ∃ i : ℕ, i < 3 ∧ ex p₀ % (24 * (q : ℤ)) = (s : ℤ) + 8 * (q : ℤ) * (i : ℤ) := by
    set r0 := ex p₀ % (24 * (q : ℤ))
    have hr0 := emod_nonneg (ex p₀) (by omega : (24 * (q : ℤ)) ≠ 0)
    have hr1 := emod_lt_of_pos (ex p₀) (by omega : (0 : ℤ) < 24 * q)
    have hrm : r0 % (8 * (q : ℤ)) = (s : ℤ) := by
      dsimp [r0]; rw [hsc, show (24 * (q : ℤ)) = (8 * (q : ℤ)) * 3 by ring1,
        Int.emod_emod_of_dvd _ ⟨3, rfl⟩]
    have hdv := emod_add_mul_ediv r0 (8 * (q : ℤ))
    rw [hrm] at hdv
    set idx := (r0 / (8 * (q : ℤ))).toNat
    have hidxc : (idx : ℤ) = r0 / (8 * (q : ℤ)) :=
      toNat_of_nonneg (Int.ediv_nonneg hr0 (by omega))
    rw [← hidxc] at hdv
    have hidx3 : idx < 3 := by
      by_contra hge
      have := mul_le_mul_of_nonneg_left (show (3 : ℤ) ≤ idx by omega)
        (show (0 : ℤ) ≤ 8 * q by omega)
      have : 0 ≤ (s : ℤ) := Nat.cast_nonneg s
      linarith
    exact ⟨idx, hidx3, by linarith⟩
  have hpdvd : ∀ (p : Fin 4 × Bool) (z : ℤ), (24 * (q : ℤ)) ∣ ex p - z →
      (24 * (q : ℤ)) ∣ ex (p.1, false) - z ∨ (24 * (q : ℤ)) ∣ ex (p.1, true) - z :=
    fun ⟨_, b⟩ _ h => by
      cases b
      · exact Or.inl h
      · exact Or.inr h
  have hf0 := hfold (ex p₀) p₀.1 (hpdvd p₀ (ex p₀) ⟨0, by ring1⟩)
  have hf1 := hfold (ex p₀ + 8 * q) q₁.1 (hpdvd q₁ _ he1)
  have hf2 := hfold (ex p₀ + 16 * q) q₂.1 (hpdvd q₂ _ he2)
  have hmod_shift : ∀ z w : ℤ, 0 ≤ w → w < 24 * q → (24 * (q : ℤ)) ∣ z - w →
      z % (24 * q) = w := fun z w hw0 hw1 ⟨m, hm⟩ => by
    rw [show z = w + m * (24 * (q : ℤ)) by linarith, add_mul_emod_self_right,
      Int.emod_eq_of_lt hw0 hw1]
  have hd0 : (24 * (q : ℤ)) ∣ ex p₀ - ex p₀ % (24 * q) :=
    ⟨ex p₀ / (24 * q), by linarith [emod_add_mul_ediv (ex p₀) (24 * (q : ℤ))]⟩
  obtain ⟨i, hi3, hi_eq⟩ := hk
  have hb0 := ha p₀.1; have hb1 := ha q₁.1; have hb2 := ha q₂.1
  have hi0 : 0 ≤ i := Nat.zero_le i; interval_cases i
  · have m0 : ex p₀ % (24 * q) = s := by simpa using hi_eq
    have m1 : (ex p₀ + 8 * q) % (24 * q) = (s : ℤ) + 8 * q :=
      hmod_shift _ _ (by omega) (by omega) (by obtain ⟨c, hc⟩ := hd0; exact ⟨c, by linarith⟩)
    have m2 : (ex p₀ + 16 * q) % (24 * q) = (s : ℤ) + 16 * q :=
      hmod_shift _ _ (by omega) (by omega) (by obtain ⟨c, hc⟩ := hd0; exact ⟨c, by linarith⟩)
    rw [m0] at hf0; rw [m1] at hf1; rw [m2] at hf2
    by_cases hle : s ≤ 4 * q
    · have e0 : a p₀.1 = s := by omega
      have e1 : a q₁.1 = 8 * q + s := by omega
      have e2 : a q₂.1 = 8 * q - s := by omega
      rw [if_pos hle, if_pos hle, if_pos hle, e0, e1, e2]
    · have e0 : a p₀.1 = s := by omega
      have e1 : a q₁.1 = 16 * q - s := by omega
      have e2 : a q₂.1 = 8 * q - s := by omega
      rw [if_neg hle, if_neg hle, if_neg hle, e0, e1, e2,
        insert_comm s (16 * q - s), pair_comm s (8 * q - s),
        insert_comm (16 * q - s) (8 * q - s)]
  · have m0 : ex p₀ % (24 * q) = (s : ℤ) + 8 * q := by push_cast at hi_eq; linarith
    have m1 : (ex p₀ + 8 * q) % (24 * q) = (s : ℤ) + 16 * q :=
      hmod_shift _ _ (by omega) (by omega) (by obtain ⟨c, hc⟩ := hd0; exact ⟨c, by linarith⟩)
    have m2 : (ex p₀ + 16 * q) % (24 * q) = s :=
      hmod_shift _ _ (by omega) (by omega) (by obtain ⟨c, hc⟩ := hd0; exact ⟨c + 1, by linarith⟩)
    rw [m0] at hf0; rw [m1] at hf1; rw [m2] at hf2
    by_cases hle : s ≤ 4 * q
    · have e0 : a p₀.1 = 8 * q + s := by omega
      have e1 : a q₁.1 = 8 * q - s := by omega
      have e2 : a q₂.1 = s := by omega
      rw [if_pos hle, if_pos hle, if_pos hle, e0, e1, e2, pair_comm (8 * q - s) s,
        insert_comm (8 * q + s) s]
    · have e0 : a p₀.1 = 16 * q - s := by omega
      have e1 : a q₁.1 = 8 * q - s := by omega
      have e2 : a q₂.1 = s := by omega
      rw [if_neg hle, if_neg hle, if_neg hle, e0, e1, e2, insert_comm (16 * q - s) (8 * q - s)]
  · have m0 : ex p₀ % (24 * q) = (s : ℤ) + 16 * q := by push_cast at hi_eq; linarith
    have m1 : (ex p₀ + 8 * q) % (24 * q) = s :=
      hmod_shift _ _ (by omega) (by omega) (by obtain ⟨c, hc⟩ := hd0; exact ⟨c + 1, by linarith⟩)
    have m2 : (ex p₀ + 16 * q) % (24 * q) = (s : ℤ) + 8 * q :=
      hmod_shift _ _ (by omega) (by omega) (by obtain ⟨c, hc⟩ := hd0; exact ⟨c + 1, by linarith⟩)
    rw [m0] at hf0; rw [m1] at hf1; rw [m2] at hf2
    by_cases hle : s ≤ 4 * q
    · have e0 : a p₀.1 = 8 * q - s := by omega
      have e1 : a q₁.1 = s := by omega
      have e2 : a q₂.1 = 8 * q + s := by omega
      rw [if_pos hle, if_pos hle, if_pos hle, e0, e1, e2, insert_comm (8 * q - s) s,
        pair_comm (8 * q - s) (8 * q + s)]
    · have e0 : a p₀.1 = 8 * q - s := by omega
      have e1 : a q₁.1 = s := by omega
      have e2 : a q₂.1 = 16 * q - s := by omega
      rw [if_neg hle, if_neg hle, if_neg hle, e0, e1, e2, pair_comm s (16 * q - s)]

private lemma threeCycle_set_extract {n : ℕ} {a : Fin 4 → ℕ}
    (hn : 1 ≤ n)
    (ha : ∀ j : Fin 4, 1 ≤ a j ∧ a j < 4 * n ∧ a j % 2 = 0)
    (hj₀ : ∃ j₀ : Fin 4, a j₀ = 2 * n)
    (hpf : ∀ j k : Fin 4, j ≠ k → a j + a k ≠ 4 * n)
    (htc : HasThreeCycle
      (fun p : Fin 4 × Bool => root (8 * n) (if p.2 then -(a p.1 : ℤ) else (a p.1 : ℤ)))
      (univ.filter (fun p : Fin 4 × Bool => a p.1 ≠ 2 * n))) :
    ∃ q t : ℕ, n = 3 * q ∧ t % 2 = 0 ∧ 2 ≤ t ∧ t + 2 ≤ 2 * q ∧
      (({a 0, a 1, a 2, a 3} : Finset ℕ) = {t, 6 * q, 8 * q - t, 8 * q + t} ∨
       ({a 0, a 1, a 2, a 3} : Finset ℕ) = {4 * q - t, 4 * q + t, 6 * q, 12 * q - t}) := by
  let ex : Fin 4 × Bool → ℤ := fun p => if p.2 then -(a p.1 : ℤ) else (a p.1 : ℤ)
  let u : Fin 4 × Bool → ℂ := fun p => root (8 * n) (ex p)
  obtain ⟨_, T, hTsub, hT3, hTsum⟩ := htc
  obtain ⟨p₀, p₁, p₂, hp01, hp02, hp12, hTeq⟩ := card_eq_three.mp hT3
  subst hTeq
  have hs : u p₀ + u p₁ + u p₂ = 0 := by
    rw [sum_insert (by simp [hp01, hp02]), sum_pair hp12, ← add_assoc] at hTsum; exact hTsum
  have h12 : (u p₁ = u p₀ * root 3 1 ∧ u p₂ = u p₀ * root 3 2) ∨
      (u p₁ = u p₀ * root 3 2 ∧ u p₂ = u p₀ * root 3 1) :=
    unit_three_sum_zero (root_norm _ _) (root_norm _ _) (root_norm _ _) hs
  obtain ⟨q₁, q₂, hq1, hq2, hTmem⟩ : ∃ q₁ q₂ : Fin 4 × Bool,
      u q₁ = u p₀ * root 3 1 ∧ u q₂ = u p₀ * root 3 2 ∧
      q₁ ∈ ({p₀, p₁, p₂} : Finset _) ∧ q₂ ∈ ({p₀, p₁, p₂} : Finset _) ∧
        p₀ ≠ q₁ ∧ p₀ ≠ q₂ ∧ q₁ ≠ q₂ := by
    rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨p₁, p₂, h1, h2, by simp, by simp, hp01, hp02, hp12⟩
    · exact ⟨p₂, p₁, h2, h1, by simp, by simp, hp02, hp01, hp12.symm⟩
  have h3n : 3 ∣ n := by
    have hr : root (24 * n) (3 * ex q₁) = root (24 * n) (3 * ex p₀ + 8 * (n : ℤ)) := by
      have h3c : (3 : ℤ) = ((3 : ℕ) : ℤ) := rfl
      rw [show 24 * n = 3 * (8 * n) by ring1, h3c, root_mul_left (by norm_num : (3 : ℕ) ≠ 0),
        root_add, root_mul_left (by norm_num : (3 : ℕ) ≠ 0),
        show root (3 * (8 * n)) (8 * (n : ℤ)) = root 3 1 by
          simpa using root_mul_right (by omega : 8 * n ≠ 0) 3 1]
      exact hq1
    obtain ⟨m, hm⟩ := (root_eq_iff (by omega) _ _).mp hr
    have h38 : (3 : ℤ) ∣ 8 * (n : ℤ) :=
      ⟨ex q₁ - ex p₀ - 8 * (n : ℤ) * m, by push_cast at hm; linarith⟩
    have hcp : IsCoprime (3 : ℤ) 8 := ⟨3, -1, by norm_num⟩
    have h3nz : (3 : ℤ) ∣ (n : ℤ) := hcp.dvd_of_dvd_mul_left h38
    exact_mod_cast h3nz
  obtain ⟨q, rfl⟩ := h3n
  have hqp : 0 < q := by omega
  have hr31 : root 3 1 = root (24 * q) (8 * (q : ℤ)) := by
    rw [show 24 * q = 3 * (8 * q) by ring1]
    simpa [mul_comm] using (root_mul_right (by omega : 8 * q ≠ 0) 3 1).symm
  have hr32 : root 3 2 = root (24 * q) (16 * (q : ℤ)) := by
    rw [show 24 * q = 3 * (8 * q) by ring1, show (16 * (q : ℤ)) = 2 * (8 * (q : ℤ)) by ring1]
    simpa [mul_comm] using (root_mul_right (by omega : 8 * q ≠ 0) 3 2).symm
  have he1 : (24 * (q : ℤ)) ∣ ex q₁ - (ex p₀ + 8 * (q : ℤ)) := by
    have h := (root_eq_iff (N := 24 * q) (by omega) (ex q₁) (ex p₀ + 8 * (q : ℤ))).mp
      (by simpa [u, show 8 * (3 * q) = 24 * q by ring1, hr31, root_add] using hq1)
    push_cast at h; exact h
  have he2 : (24 * (q : ℤ)) ∣ ex q₂ - (ex p₀ + 16 * (q : ℤ)) := by
    have h := (root_eq_iff (N := 24 * q) (by omega) (ex q₂) (ex p₀ + 16 * (q : ℤ))).mp
      (by simpa [u, show 8 * (3 * q) = 24 * q by ring1, hr32, root_add] using hq2)
    push_cast at h; exact h
  have hex_bd : ∀ p : Fin 4 × Bool,
      ex p = (a p.1 : ℤ) ∨ ex p = -(a p.1 : ℤ) := fun ⟨_, b⟩ => by
    cases b <;> simp [ex]
  have hp0_ne : a p₀.1 ≠ 6 * q := by
    simpa [show 2 * (3 * q) = 6 * q by ring1] using (mem_filter.mp (hTsub (by simp))).2
  have hq1_ne : a q₁.1 ≠ 6 * q := by
    simpa [show 2 * (3 * q) = 6 * q by ring1] using (mem_filter.mp (hTsub hTmem.1)).2
  have hq2_ne : a q₂.1 ≠ 6 * q := by
    simpa [show 2 * (3 * q) = 6 * q by ring1] using (mem_filter.mp (hTsub hTmem.2.1)).2
  have hfst_ne : p₀.1 ≠ q₁.1 ∧ p₀.1 ≠ q₂.1 ∧ q₁.1 ≠ q₂.1 := by
    have hmb : ∀ m : ℤ, -48 * (q : ℤ) < 24 * (q : ℤ) * m → 24 * (q : ℤ) * m < 24 * (q : ℤ) →
        m = -1 ∨ m = 0 := fun m hl hu => by
      have h1 : -2 < m := lt_of_mul_lt_mul_left (by linarith) (by omega : (0 : ℤ) ≤ 24 * q)
      have h2 : m < 1 := lt_of_mul_lt_mul_left (by linarith) (by omega : (0 : ℤ) ≤ 24 * q)
      omega
    have hno_diff : ∀ x y : Fin 4 × Bool, (24 * (q : ℤ)) ∣ ex y - (ex x + 8 * (q : ℤ)) →
        (a x.1 = 4 * q ∨ a x.1 = 8 * q ∨ a y.1 = 4 * q ∨ a y.1 = 8 * q) →
        a x.1 = 4 * q ∧ a y.1 = 4 * q ∨ a x.1 = 8 * q ∧ a y.1 = 8 * q := fun x y ⟨m, hm⟩ ho => by
      have bx := ha x.1; have by_ := ha y.1
      have hxm : |(ex x : ℤ)| < 12 * q := by rcases hex_bd x with e | e <;> (rw [abs_lt]; omega)
      have hym : |(ex y : ℤ)| < 12 * q := by rcases hex_bd y with e | e <;> (rw [abs_lt]; omega)
      rw [abs_lt] at hxm hym
      rcases hmb m (by linarith) (by linarith) with rfl | rfl <;>
        (rcases hex_bd x with ex0 | ex0 <;> rcases hex_bd y with ey0 | ey0 <;> omega)
    have hno_eq : ∀ x y : Fin 4 × Bool, x.1 = y.1 →
        (24 * (q : ℤ)) ∣ ex y - (ex x + 8 * (q : ℤ)) →
        a x.1 = 4 * q ∨ a x.1 = 8 * q := fun x y hxy ⟨m, hm⟩ => by
      rcases x with ⟨jx, bx⟩; rcases y with ⟨jy, by_⟩
      dsimp only at hxy; subst hxy
      have hb := ha jx
      have hbz : (1 : ℤ) ≤ a jx ∧ (a jx : ℤ) < 12 * q := by omega
      cases bx <;> cases by_ <;> dsimp [ex] at hm
      · rcases hmb m (by linarith) (by linarith) with rfl | rfl <;> linarith
      · rcases hmb m (by linarith) (by linarith) with rfl | rfl
        · exact Or.inr (by exact_mod_cast (show (a jx : ℤ) = 8 * q by linarith))
        · linarith
      · rcases hmb m (by linarith) (by linarith) with rfl | rfl
        · linarith
        · exact Or.inl (by exact_mod_cast (show (a jx : ℤ) = 4 * q by linarith))
      · rcases hmb m (by linarith) (by linarith) with rfl | rfl <;> linarith
    have he2' : (24 * (q : ℤ)) ∣ ex p₀ - (ex q₂ + 8 * (q : ℤ)) := by
      obtain ⟨m, hm⟩ := he2; exact ⟨-m - 1, by linarith⟩
    have he12 : (24 * (q : ℤ)) ∣ ex q₂ - (ex q₁ + 8 * (q : ℤ)) := by
      obtain ⟨m1, hm1⟩ := he1; obtain ⟨m2, hm2⟩ := he2; exact ⟨m2 - m1, by linarith⟩
    have hno48 : ¬ (a p₀.1 = 4 * q ∨ a p₀.1 = 8 * q) := fun h48 => by
      have r1 := hno_diff p₀ q₁ he1 (h48.imp id Or.inl)
      have r2 := hno_diff q₂ p₀ he2' (Or.inr (Or.inr h48))
      have h3eq : a p₀.1 = a q₁.1 ∧ a p₀.1 = a q₂.1 := by omega
      have : u p₀ = u q₁ ∨ u p₀ = u q₂ ∨ u q₁ = u q₂ := by
        have hu_eq : ∀ z w : Fin 4 × Bool, a z.1 = a w.1 → z.2 = w.2 → u z = u w := by
          rintro ⟨jz, bz⟩ ⟨jw, bw⟩ ha' hb'; dsimp at ha' hb'
          subst hb'; simp [u, ex, ha']
        have hb3 : p₀.2 = q₁.2 ∨ p₀.2 = q₂.2 ∨ q₁.2 = q₂.2 := by
          rcases p₀ with ⟨_, b0⟩; rcases q₁ with ⟨_, b1⟩; rcases q₂ with ⟨_, b2⟩
          cases b0 <;> cases b1 <;> cases b2 <;> simp
        exact hb3.elim (fun h => Or.inl (hu_eq _ _ h3eq.1 h))
          (fun h => h.elim (fun h => Or.inr (Or.inl (hu_eq _ _ h3eq.2 h)))
            (fun h => Or.inr (Or.inr (hu_eq _ _ (h3eq.1.symm.trans h3eq.2) h))))
      have h31 : root 3 1 ≠ 1 := fun h => by
        have := (root_eq_one_iff (by norm_num : 0 < 3) 1).mp h; omega
      have h32 : root 3 2 ≠ 1 := fun h => by
        have := (root_eq_one_iff (by norm_num : 0 < 3) 2).mp h; omega
      have h312 : root 3 1 ≠ root 3 2 := fun h => by
        have := (root_eq_iff (by norm_num : 0 < 3) 1 2).mp h; omega
      have hu0 : u p₀ ≠ 0 := fun h => by
        have := root_norm (8 * (3 * q)) (ex p₀); simp [u, h] at this
      rcases this with e | e | e
      · exact h31 (mul_left_cancel₀ hu0 (by rw [← hq1, ← e, mul_one]))
      · exact h32 (mul_left_cancel₀ hu0 (by rw [← hq2, ← e, mul_one]))
      · exact h312 (mul_left_cancel₀ hu0 (by rw [← hq1, ← hq2, e]))
    refine ⟨fun h => hno48 (hno_eq p₀ q₁ h he1), fun h => ?_, fun h => ?_⟩
    · have := hno_diff q₂ p₀ he2' ((hno_eq q₂ p₀ h.symm he2').imp id Or.inl)
      exact hno48 (by omega)
    · have := hno_diff p₀ q₁ he1 (Or.inr (Or.inr (hno_eq q₁ q₂ h he12)))
      exact hno48 (by omega)
  obtain ⟨j₀, hj₀e⟩ := hj₀
  rw [show 2 * (3 * q) = 6 * q by ring1] at hj₀e
  have h4set : ({a 0, a 1, a 2, a 3} : Finset ℕ) = {6 * q, a p₀.1, a q₁.1, a q₂.1} := by
    have hcard4 : ({j₀, p₀.1, q₁.1, q₂.1} : Finset (Fin 4)).card = 4 := by
      have nj0 : j₀ ∉ ({p₀.1, q₁.1, q₂.1} : Finset (Fin 4)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => hp0_ne (h ▸ hj₀e), fun h => hq1_ne (h ▸ hj₀e),
          fun h => hq2_ne (h ▸ hj₀e)⟩
      rw [card_insert_of_notMem nj0,
        card_insert_of_notMem (by simp [hfst_ne.1, hfst_ne.2.1]),
        card_insert_of_notMem (by simp [hfst_ne.2.2]), card_singleton]
    have huniv : ({j₀, p₀.1, q₁.1, q₂.1} : Finset (Fin 4)) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simp [hcard4])
    ext x; simp only [mem_insert, mem_singleton]
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have hmem : ∀ j : Fin 4, x = a j →
          x = 6 * q ∨ x = a p₀.1 ∨ x = a q₁.1 ∨ x = a q₂.1 := fun j hxj => by
        have hj : j ∈ ({j₀, p₀.1, q₁.1, q₂.1} : Finset (Fin 4)) := huniv ▸ mem_univ j
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> [left; right; right; right] <;> simp [hxj, hj₀e]
      rcases hx with h | h | h | h
      · exact hmem 0 h
      · exact hmem 1 h
      · exact hmem 2 h
      · exact hmem 3 h
    · have hmem : ∀ j : Fin 4, a j = a 0 ∨ a j = a 1 ∨ a j = a 2 ∨ a j = a 3 := fun j => by
        fin_cases j <;> simp
      rcases hx with rfl | rfl | rfl | rfl
      · rw [← hj₀e]; exact hmem j₀
      · exact hmem p₀.1
      · exact hmem q₁.1
      · exact hmem q₂.1
  have hfold : ∀ z : ℤ, ∀ j : Fin 4, (24 * (q : ℤ)) ∣ ex (j, false) - z ∨
      (24 * (q : ℤ)) ∣ ex (j, true) - z →
      (a j : ℤ) = z % (24 * q) ∨ (a j : ℤ) = 24 * q - z % (24 * q) := fun z j hd => by
    have hb := ha j
    have hr0 := emod_nonneg z (by omega : (24 * (q : ℤ)) ≠ 0)
    have hr1 := emod_lt_of_pos z (by omega : (0 : ℤ) < 24 * q)
    have hdiv := emod_add_mul_ediv z (24 * (q : ℤ))
    rcases hd with ⟨m, hm⟩ | ⟨m, hm⟩ <;> simp only [ex, ↓reduceIte, Bool.false_eq_true] at hm
    · left
      have : m + z / (24 * (q : ℤ)) = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h1
        · have := mul_le_mul_of_nonneg_left (show m + z / (24 * (q : ℤ)) ≤ -1 by omega)
            (show (0 : ℤ) ≤ 24 * q by omega)
          linarith
        · have := mul_le_mul_of_nonneg_left (show 1 ≤ m + z / (24 * (q : ℤ)) by omega)
            (show (0 : ℤ) ≤ 24 * q by omega)
          linarith
      have h0 : 24 * (q : ℤ) * (m + z / (24 * (q : ℤ))) = 0 := by rw [this, mul_zero]
      linarith
    · right
      have : m + z / (24 * (q : ℤ)) = -1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h1
        · have := mul_le_mul_of_nonneg_left (show m + z / (24 * (q : ℤ)) ≤ -2 by omega)
            (show (0 : ℤ) ≤ 24 * q by omega)
          linarith
        · have := mul_le_mul_of_nonneg_left (show 0 ≤ m + z / (24 * (q : ℤ)) by omega)
            (show (0 : ℤ) ≤ 24 * q by omega)
          linarith
      have h0 : 24 * (q : ℤ) * (m + z / (24 * (q : ℤ))) = -24 * (q : ℤ) := by rw [this]; ring1
      linarith
  set s := ((ex p₀) % (8 * (q : ℤ))).toNat
  have hsc : (s : ℤ) = ex p₀ % (8 * (q : ℤ)) := toNat_of_nonneg (emod_nonneg _ (by omega))
  have hslt : s < 8 * q := by have := emod_lt_of_pos (ex p₀) (by omega : (0 : ℤ) < 8 * q); omega
  have hseven : s % 2 = 0 := by
    have hp0e : (2 : ℤ) ∣ ex p₀ := by
      have : (2 : ℤ) ∣ (a p₀.1 : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero (ha p₀.1).2.2
      rcases hex_bd p₀ with e0 | e0 <;> simp [e0, this]
    have h8 : (2 : ℤ) ∣ 8 * (q : ℤ) * (ex p₀ / (8 * (q : ℤ))) :=
      ⟨4 * (q : ℤ) * (ex p₀ / (8 * (q : ℤ))), by ring1⟩
    have hs2 : (2 : ℤ) ∣ (s : ℤ) := by
      have := dvd_sub hp0e h8
      rwa [show ex p₀ - 8 * (q : ℤ) * (ex p₀ / (8 * (q : ℤ))) = (s : ℤ) by
        linarith [emod_add_mul_ediv (ex p₀) (8 * (q : ℤ))]] at this
    have : 2 ∣ s := by exact_mod_cast hs2
    omega
  have htriple := threeCycle_triple_eq (by omega : 0 < q) hslt hsc ha he1 he2 hfold
  set u₀ := if s ≤ 4 * q then s else 8 * q - s
  have hu0_even : u₀ % 2 = 0 := by dsimp [u₀]; split_ifs <;> omega
  have hu0_set : ({a 0, a 1, a 2, a 3} : Finset ℕ) = {u₀, 6 * q, 8 * q - u₀, 8 * q + u₀} := by
    rw [h4set]
    have htr : ({a p₀.1, a q₁.1, a q₂.1} : Finset ℕ) = {u₀, 8 * q + u₀, 8 * q - u₀} := by
      rw [htriple]; dsimp [u₀]; split_ifs with hle
      · rfl
      · have e1 : 16 * q - s = 8 * q + (8 * q - s) := by omega
        have e2 : 8 * q - (8 * q - s) = s := by omega
        rw [e1, e2]
    rw [htr, insert_comm (6 * q) u₀, pair_comm (8 * q + u₀) (8 * q - u₀)]
  have hu0_pos : 0 < u₀ ∧ u₀ < 4 * q ∧ u₀ ≠ 2 * q := by
    have hmem0 : u₀ ∈ ({a 0, a 1, a 2, a 3} : Finset ℕ) := by rw [hu0_set]; simp
    have hmem1 : 8 * q + u₀ ∈ ({a 0, a 1, a 2, a 3} : Finset ℕ) := by rw [hu0_set]; simp
    have hpos : 1 ≤ u₀ := by
      simp only [mem_insert, mem_singleton] at hmem0
      rcases hmem0 with h | h | h | h <;> [have := ha 0; have := ha 1; have := ha 2;
        have := ha 3] <;> omega
    have hlt : 8 * q + u₀ < 12 * q := by
      simp only [mem_insert, mem_singleton] at hmem1
      rcases hmem1 with h | h | h | h <;> [have := ha 0; have := ha 1; have := ha 2;
        have := ha 3] <;> omega
    have hne2 : u₀ ≠ 2 * q := fun he => by
      have : 8 * q - u₀ = 6 * q := by omega
      have hne_all : ∀ x ∈ ({a p₀.1, a q₁.1, a q₂.1} : Finset ℕ), x ≠ 6 * q := by
        simp [hp0_ne, hq1_ne, hq2_ne]
      refine hne_all (6 * q) ?_ rfl
      rw [htriple]; dsimp [u₀] at he; split_ifs at he ⊢ <;> simp <;> omega
    exact ⟨by omega, by omega, hne2⟩
  rcases lt_or_gt_of_ne hu0_pos.2.2 with hlt2 | hgt2
  · exact ⟨q, u₀, rfl, hu0_even, by omega, by omega, Or.inl hu0_set⟩
  · refine ⟨q, 4 * q - u₀, rfl, by omega, by omega, by omega, Or.inr ?_⟩
    have e1 : 4 * q - (4 * q - u₀) = u₀ := by omega
    have e2 : 4 * q + (4 * q - u₀) = 8 * q - u₀ := by omega
    have e3 : 12 * q - (4 * q - u₀) = 8 * q + u₀ := by omega
    rw [hu0_set, e1, e2, e3]; clear * -
    ext x; simp only [mem_insert, mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp,
      by rintro (rfl | rfl | rfl | rfl) <;> simp⟩

private lemma four_cosine_zero_verify {m a₀ a₁ a₂ a₃ : ℕ} (hm : 0 < m)
    (h : root (2 * m) (a₀ : ℤ) + root (2 * m) (-(a₀ : ℤ)) +
      (root (2 * m) (a₁ : ℤ) + root (2 * m) (-(a₁ : ℤ))) +
      (root (2 * m) (a₂ : ℤ) + root (2 * m) (-(a₂ : ℤ))) +
      (root (2 * m) (a₃ : ℤ) + root (2 * m) (-(a₃ : ℤ))) = 0) :
    cos (rp * (a₀ : ℝ) / (m : ℝ)) + cos (rp * (a₁ : ℝ) / (m : ℝ)) +
      cos (rp * (a₂ : ℝ) / (m : ℝ)) + cos (rp * (a₃ : ℝ) / (m : ℝ)) = 0 := by
  simp only [root_two_mul_add_neg hm, Int.cast_natCast] at h
  have hre := congr_arg Complex.re h
  simp only [add_re, Complex.ofReal_re, Complex.zero_re] at hre
  linarith

private lemma three_cycle_root_sum {M : ℕ} (hM : 0 < M) (x : ℤ) :
    root (3 * M) x + root (3 * M) (x + (M : ℤ)) + root (3 * M) (x + 2 * (M : ℤ)) = 0 := by
  have h3 := prime_root_sum prime_three
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at h3
  have h1 : root (3 * M) (M : ℤ) = root 3 1 := by
    simpa [mul_comm] using root_mul_right hM.ne' 3 1
  have h2 : root (3 * M) (2 * (M : ℤ)) = root 3 2 := by
    simpa [mul_comm] using root_mul_right hM.ne' 3 2
  rw [root_add, root_add, h1, h2]
  calc root (3 * M) x + root (3 * M) x * root 3 1 + root (3 * M) x * root 3 2
      = root (3 * M) x * (root 3 0 + root 3 1 + root 3 2) := by rw [root_zero]; ring1
    _ = 0 := by rw [h3, mul_zero]

private lemma four_cos_sum_pent1 :
    cos (rp * 12 / 60) + cos (rp * 30 / 60) + cos (rp * 36 / 60) + cos (rp * 40 / 60) = 0 := by
  have h := four_cosine_zero_verify (m := 60) (a₀ := 12) (a₁ := 30) (a₂ := 36) (a₃ := 40)
    (by norm_num) ?_
  · simpa using h
  · have h5 := prime_root_sum prime_five
    simp only [sum_range_succ, sum_range_zero, zero_add] at h5
    have h5' : root 120 0 + root 120 24 + root 120 48 + root 120 72 + root 120 96 = 0 := by
      have sc : ∀ k : ℕ, root 5 (k : ℤ) = root 120 (24 * (k : ℤ)) := fun k => by
        simpa using (root_mul_left (by norm_num : (24 : ℕ) ≠ 0) 5 (k : ℤ)).symm
      simp only [sc] at h5; simpa using h5
    have h3 : root 120 0 + root 120 40 + root 120 80 = 0 := by
      simpa using three_cycle_root_sum (M := 40) (by norm_num) 0
    have hneg : ∀ k : ℤ, root 120 (k + 60) = -root 120 k := root_add_half (by norm_num)
    have hper : ∀ a b : ℤ, (120 : ℤ) ∣ a - b → root 120 a = root 120 b := fun a b hd =>
      (root_eq_iff (by norm_num) a b).mpr hd
    rw [hper 72 (-48) ⟨1, by norm_num⟩] at h5'
    simp only [Nat.reduceMul, Nat.cast_ofNat]
    rw [hper 12 (-48 + 60) ⟨0, by norm_num⟩, hneg (-48),
      hper (-12) (48 + 60) ⟨-1, by norm_num⟩, hneg 48,
      hper (-30) (30 + 60) ⟨-1, by norm_num⟩, hneg 30,
      hper 36 (96 + 60) ⟨-1, by norm_num⟩, hneg 96,
      hper (-36) (24 + 60) ⟨-1, by norm_num⟩, hneg 24,
      hper (-40) 80 ⟨-1, by norm_num⟩]
    linear_combination h3 - h5'

private lemma four_cos_sum_pent2 :
    cos (rp * 8 / 60) + cos (rp * 32 / 60) + cos (rp * 36 / 60) + cos (rp * 40 / 60) = 0 := by
  have h := four_cosine_zero_verify (m := 60) (a₀ := 8) (a₁ := 32) (a₂ := 36) (a₃ := 40)
    (by norm_num) ?_
  · simpa using h
  · have h5 := prime_root_sum prime_five
    simp only [sum_range_succ, sum_range_zero, zero_add] at h5
    have h5' : root 120 0 + root 120 24 + root 120 48 + root 120 72 + root 120 96 = 0 := by
      have sc : ∀ k : ℕ, root 5 (k : ℤ) = root 120 (24 * (k : ℤ)) := fun k => by
        simpa using (root_mul_left (by norm_num : (24 : ℕ) ≠ 0) 5 (k : ℤ)).symm
      simp only [sc] at h5; simpa using h5
    have h3a : root 120 0 + root 120 40 + root 120 80 = 0 := by
      simpa using three_cycle_root_sum (M := 40) (by norm_num) 0
    have h3b : root 120 8 + root 120 48 + root 120 88 = 0 := by
      simpa using three_cycle_root_sum (M := 40) (by norm_num) 8
    have h3c : root 120 32 + root 120 72 + root 120 112 = 0 := by
      simpa using three_cycle_root_sum (M := 40) (by norm_num) 32
    have hneg : ∀ k : ℤ, root 120 (k + 60) = -root 120 k := root_add_half (by norm_num)
    have hper : ∀ a b : ℤ, (120 : ℤ) ∣ a - b → root 120 a = root 120 b := fun a b hd =>
      (root_eq_iff (by norm_num) a b).mpr hd
    simp only [Nat.reduceMul, Nat.cast_ofNat]
    rw [hper (-8) 112 ⟨-1, by norm_num⟩, hper (-32) 88 ⟨-1, by norm_num⟩,
      hper 36 (96 + 60) ⟨-1, by norm_num⟩, hneg 96,
      hper (-36) (24 + 60) ⟨-1, by norm_num⟩, hneg 24,
      hper (-40) 80 ⟨-1, by norm_num⟩]
    linear_combination h3a + h3b + h3c - h5'

private lemma four_cos_sum_pent3 :
    cos (rp * 4 / 60) + cos (rp * 20 / 60) + cos (rp * 44 / 60) + cos (rp * 48 / 60) = 0 := by
  have h := four_cosine_zero_verify (m := 60) (a₀ := 4) (a₁ := 20) (a₂ := 44) (a₃ := 48)
    (by norm_num) ?_
  · simpa using h
  · have h5 := prime_root_sum prime_five
    simp only [sum_range_succ, sum_range_zero, zero_add] at h5
    have h5' : root 120 0 + root 120 24 + root 120 48 + root 120 72 + root 120 96 = 0 := by
      have sc : ∀ k : ℕ, root 5 (k : ℤ) = root 120 (24 * (k : ℤ)) := fun k => by
        simpa using (root_mul_left (by norm_num : (24 : ℕ) ≠ 0) 5 (k : ℤ)).symm
      simp only [sc] at h5; simpa using h5
    have h3a : root 120 60 + root 120 100 + root 120 140 = 0 := by
      simpa using three_cycle_root_sum (M := 40) (by norm_num) 60
    have h3b : root 120 4 + root 120 44 + root 120 84 = 0 := by
      simpa using three_cycle_root_sum (M := 40) (by norm_num) 4
    have h3c : root 120 36 + root 120 76 + root 120 116 = 0 := by
      simpa using three_cycle_root_sum (M := 40) (by norm_num) 36
    have hneg : ∀ k : ℤ, root 120 (k + 60) = -root 120 k := root_add_half (by norm_num)
    have hper : ∀ a b : ℤ, (120 : ℤ) ∣ a - b → root 120 a = root 120 b := fun a b hd =>
      (root_eq_iff (by norm_num) a b).mpr hd
    rw [hper 60 (0 + 60) ⟨0, by norm_num⟩, hneg 0, hper 140 20 ⟨1, by norm_num⟩] at h3a
    rw [hper 84 (24 + 60) ⟨0, by norm_num⟩, hneg 24] at h3b
    rw [hper 36 (96 + 60) ⟨-1, by norm_num⟩, hneg 96] at h3c
    simp only [Nat.reduceMul, Nat.cast_ofNat]
    rw [hper (-4) 116 ⟨-1, by norm_num⟩, hper (-20) 100 ⟨-1, by norm_num⟩,
      hper (-44) 76 ⟨-1, by norm_num⟩, hper (-48) 72 ⟨-1, by norm_num⟩]
    linear_combination h5' + h3a + h3b + h3c

private lemma four_cos_sum_hept :
    cos (rp * 12 / 84) + cos (rp * 36 / 84) + cos (rp * 56 / 84) + cos (rp * 60 / 84) = 0 := by
  have h := four_cosine_zero_verify (m := 84) (a₀ := 12) (a₁ := 36) (a₂ := 56) (a₃ := 60)
    (by norm_num) ?_
  · simpa using h
  · have h7 := prime_root_sum prime_seven
    simp only [sum_range_succ, sum_range_zero, zero_add] at h7
    have h7' : root 168 0 + root 168 24 + root 168 48 + root 168 72 +
        root 168 96 + root 168 120 + root 168 144 = 0 := by
      have sc : ∀ k : ℕ, root 7 (k : ℤ) = root 168 (24 * (k : ℤ)) := fun k => by
        simpa using (root_mul_left (by norm_num : (24 : ℕ) ≠ 0) 7 (k : ℤ)).symm
      simp only [sc] at h7; simpa using h7
    have h3 : root 168 0 + root 168 56 + root 168 112 = 0 := by
      simpa using three_cycle_root_sum (M := 56) (by norm_num) 0
    have hneg : ∀ k : ℤ, root 168 (k + 84) = -root 168 k := root_add_half (by norm_num)
    have hper : ∀ a b : ℤ, (168 : ℤ) ∣ a - b → root 168 a = root 168 b := fun a b hd =>
      (root_eq_iff (by norm_num) a b).mpr hd
    simp only [Nat.reduceMul, Nat.cast_ofNat]; rw [hper 12 (96 + 84) ⟨-1, by norm_num⟩, hneg 96,
      hper (-12) (72 + 84) ⟨-1, by norm_num⟩, hneg 72,
      hper 36 (120 + 84) ⟨-1, by norm_num⟩, hneg 120,
      hper (-36) (48 + 84) ⟨-1, by norm_num⟩, hneg 48,
      hper (-56) 112 ⟨-1, by norm_num⟩,
      hper 60 (144 + 84) ⟨-1, by norm_num⟩, hneg 144,
      hper (-60) (24 + 84) ⟨-1, by norm_num⟩, hneg 24]
    linear_combination h3 - h7'

private lemma scale_support {M k : ℕ} (hM : 0 < M) (hk : 0 < k) {g : Fin 4 → ℕ}
    (hb : ∀ j : Fin 4, 1 ≤ g j ∧ g j < 4 * M ∧ g j % 2 = 0)
    (hpos : g 0 + g 2 < 4 * M)
    (hcos : cos (rp * (g 0 : ℝ) / (4 * M : ℝ)) + cos (rp * ((4 * M - g 1 : ℕ) : ℝ) / (4 * M : ℝ)) +
      cos (rp * (g 2 : ℝ) / (4 * M : ℝ)) + cos (rp * ((4 * M - g 3 : ℕ) : ℝ) / (4 * M : ℝ)) = 0) :
    IsSquareSupportTuple (M * k) (fun j => k * g j) := by
  have hsc : ∀ x : ℕ, rp * ((k * x : ℕ) : ℝ) / (4 * ((M * k : ℕ) : ℝ)) =
      rp * (x : ℝ) / (4 * (M : ℝ)) := fun x => by
    have : (k : ℝ) ≠ 0 := by positivity
    have : (M : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  have h1 := cos_pi_sub_div (by omega : 0 < 4 * M) (hb 1).2.1.le
  have h3 := cos_pi_sub_div (by omega : 0 < 4 * M) (hb 3).2.1.le
  simp only [Nat.cast_mul, cast_ofNat] at h1 h3
  rw [h1, h3] at hcos
  refine ⟨fun j => ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hk.ne' (by have := (hb j).1; omega)),
      by have := (hb j).2.1; calc k * g j < k * (4 * M) := (Nat.mul_lt_mul_left hk).mpr this
        _ = 4 * (M * k) := by ring1,
      by simp [Nat.mul_mod, (hb j).2.2, (hb 0).2.2]⟩,
    by simp only [hsc]; linarith,
    by simp only [hsc]
       have hp := (cos_add_pos_iff (m := 4 * M) (by omega) (hb 0).2.1.le (hb 2).2.1.le).mpr hpos
       simpa [Nat.cast_mul] using hp⟩

private lemma sporadic_tuple_isSupport {n : ℕ} (hn : 1 ≤ n) {d : Fin 4 → ℕ}
    (h : IsPentInDiskTuple n d ∨ IsPentExtTuple n d ∨ IsHeptExtTuple n d) :
    IsSquareSupportTuple n d := by
  have hmk15 : ∀ g : Fin 4 → ℕ, (∀ j : Fin 4, 1 ≤ g j ∧ g j < 60 ∧ g j % 2 = 0) →
      g 0 + g 2 < 60 →
      cos (rp * (g 0 : ℝ) / 60) + cos (rp * ((60 - g 1 : ℕ) : ℝ) / 60) +
        cos (rp * (g 2 : ℝ) / 60) + cos (rp * ((60 - g 3 : ℕ) : ℝ) / 60) = 0 →
      15 ∣ n → d ∈ dihedralOrbit (fun j => n / 15 * g j) → IsSquareSupportTuple n d := by
    intro g hb hp hc h15 ⟨s, hs_eq⟩; rw [← hs_eq]
    have hnk : 15 * (n / 15) = n := Nat.mul_div_cancel' h15
    have hk : 0 < n / 15 := by omega
    have h60c : (4 : ℝ) * ((15 : ℕ) : ℝ) = 60 := by norm_num
    have hs := scale_support (M := 15) (k := n / 15) (by norm_num) hk hb hp
      (by rw [h60c]; exact hc)
    rw [hnk] at hs; exact dihedralAct_support s hs
  have hmk21 : ∀ g : Fin 4 → ℕ, (∀ j : Fin 4, 1 ≤ g j ∧ g j < 84 ∧ g j % 2 = 0) →
      g 0 + g 2 < 84 →
      cos (rp * (g 0 : ℝ) / 84) + cos (rp * ((84 - g 1 : ℕ) : ℝ) / 84) +
        cos (rp * (g 2 : ℝ) / 84) + cos (rp * ((84 - g 3 : ℕ) : ℝ) / 84) = 0 →
      21 ∣ n → d ∈ dihedralOrbit (fun j => n / 21 * g j) → IsSquareSupportTuple n d := by
    intro g hb hp hc h21 ⟨s, hs_eq⟩; rw [← hs_eq]
    have hnk : 21 * (n / 21) = n := Nat.mul_div_cancel' h21
    have hk : 0 < n / 21 := by omega
    have h84c : (4 : ℝ) * ((21 : ℕ) : ℝ) = 84 := by norm_num
    have hs := scale_support (M := 21) (k := n / 21) (by norm_num) hk hb hp
      (by rw [h84c]; exact hc)
    rw [hnk] at hs; exact dihedralAct_support s hs
  have c1 := four_cos_sum_pent1; have c2 := four_cos_sum_pent2
  have c3 := four_cos_sum_pent3; have c4 := four_cos_sum_hept
  rcases h with ⟨h15, g, hg, hd⟩ | ⟨h15, g, hg, hd⟩ | ⟨h21, g, hg, hd⟩
  · simp only [sporadicPentInDisk, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      exact hmk15 _ (fun j => by fin_cases j <;> simp [quad]) (by simp [quad])
        (by simp only [quad_0, quad_1, quad_2, quad_3]; norm_num; linarith) h15 hd
  · simp only [sporadicPentExt, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      exact hmk15 _ (fun j => by fin_cases j <;> simp [quad]) (by simp [quad])
        (by simp only [quad_0, quad_1, quad_2, quad_3]; norm_num; linarith) h15 hd
  · simp only [sporadicHeptExt, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      exact hmk21 _ (fun j => by fin_cases j <;> simp [quad]) (by simp [quad])
        (by simp only [quad_0, quad_1, quad_2, quad_3]; norm_num; linarith) h21 hd

private lemma trigonal_tuple_isSupport {n : ℕ} {d : Fin 4 → ℕ}
    (h : IsTrigonalTuple n d) : IsSquareSupportTuple n d := by
  obtain ⟨q, t, rfl, hte, ht2, htle, horb⟩ := h
  have htrig : cos (rp * (t : ℝ) / (12 * (q : ℝ))) +
      cos (rp * (6 * (q : ℝ)) / (12 * (q : ℝ))) +
      cos (rp * ((8 * q - t : ℕ) : ℝ) / (12 * (q : ℝ))) +
      cos (rp * ((8 * q + t : ℕ) : ℝ) / (12 * (q : ℝ))) = 0 := by
    have h0 := four_cosine_zero_verify (m := 12 * q) (a₀ := t) (a₁ := 6 * q)
      (a₂ := 8 * q - t) (a₃ := 8 * q + t) (by omega) ?_
    · simpa [Nat.cast_mul, mul_assoc] using h0
    · have h3a := three_cycle_root_sum (M := 8 * q) (by omega) (t : ℤ)
      have h3b := three_cycle_root_sum (M := 8 * q) (by omega) (-(t : ℤ))
      rw [show 3 * (8 * q) = 2 * (12 * q) by ring1] at h3a h3b
      have h6 : root (2 * (12 * q)) ((6 * q : ℕ) : ℤ) +
          root (2 * (12 * q)) (-((6 * q : ℕ) : ℤ)) = 0 := by
        have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [root_two_mul_add_neg (by omega), Int.cast_natCast,
          show rp * ((6 * q : ℕ) : ℝ) / ((12 * q : ℕ) : ℝ) = rp / 2 by
            push_cast; field_simp; ring1,
          Real.cos_pi_div_two, mul_zero, Complex.ofReal_zero]
      have p1 : root (2 * (12 * q)) (((8 * q - t : ℕ) : ℤ)) =
          root (2 * (12 * q)) (-(t : ℤ) + (8 * q : ℕ)) := by congr 1; omega
      have p2 : root (2 * (12 * q)) (-(((8 * q - t : ℕ) : ℤ))) =
          root (2 * (12 * q)) ((t : ℤ) + 2 * (8 * q : ℕ)) :=
        (root_eq_iff (by omega) _ _).mpr ⟨-1, by omega⟩
      have p3 : root (2 * (12 * q)) (((8 * q + t : ℕ) : ℤ)) =
          root (2 * (12 * q)) ((t : ℤ) + (8 * q : ℕ)) := by congr 1; push_cast; ring1
      have p4 : root (2 * (12 * q)) (-(((8 * q + t : ℕ) : ℤ))) =
          root (2 * (12 * q)) (-(t : ℤ) + 2 * (8 * q : ℕ)) :=
        (root_eq_iff (by omega) _ _).mpr ⟨-1, by omega⟩
      rw [h6, p1, p2, p3, p4]; push_cast at h3a h3b ⊢; linear_combination h3a + h3b
  have h12c : (4 : ℝ) * ((3 * q : ℕ) : ℝ) = ((12 * q : ℕ) : ℝ) := by push_cast; ring1
  have hc6 : cos (rp * ((6 * q : ℕ) : ℝ) / (4 * ((3 * q : ℕ) : ℝ))) = 0 := by
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show rp * ((6 * q : ℕ) : ℝ) / (4 * ((3 * q : ℕ) : ℝ)) = rp / 2 by
      push_cast; field_simp; ring1,
      Real.cos_pi_div_two]
  have hsub : ∀ x : ℕ, x ≤ 12 * q →
      cos (rp * ((12 * q - x : ℕ) : ℝ) / (4 * ((3 * q : ℕ) : ℝ))) =
        -cos (rp * (x : ℝ) / (4 * ((3 * q : ℕ) : ℝ))) := fun x hx => by
    rw [h12c]; exact cos_pi_sub_div (m := 12 * q) (by omega) hx
  have h4m := hsub (8 * q + t) (by omega)
  have h4p := hsub (8 * q - t) (by omega)
  rw [show 12 * q - (8 * q + t) = 4 * q - t by omega] at h4m
  rw [show 12 * q - (8 * q - t) = 4 * q + t by omega] at h4p
  have htr' : cos (rp * (t : ℝ) / (4 * ((3 * q : ℕ) : ℝ))) +
      cos (rp * ((8 * q - t : ℕ) : ℝ) / (4 * ((3 * q : ℕ) : ℝ))) +
      cos (rp * ((8 * q + t : ℕ) : ℝ) / (4 * ((3 * q : ℕ) : ℝ))) = 0 := by
    have e1 : (4 : ℝ) * ((3 * q : ℕ) : ℝ) = 12 * (q : ℝ) := by push_cast; ring1
    have e2 : ((6 * q : ℕ) : ℝ) = 6 * (q : ℝ) := by push_cast; ring1
    have hc6' : cos (rp * (6 * (q : ℝ)) / (12 * (q : ℝ))) = 0 := by rwa [← e2, ← e1]
    rw [e1]; linarith
  have hpos_mk : ∀ a b : ℕ, a ≤ 12 * q → b ≤ 12 * q → a + b < 12 * q →
      0 < cos (rp * (a : ℝ) / (4 * ((3 * q : ℕ) : ℝ))) +
        cos (rp * (b : ℝ) / (4 * ((3 * q : ℕ) : ℝ))) := fun a b ha hb hab => by
    have hp := (cos_add_pos_iff (m := 12 * q) (by omega) ha hb).mpr hab
    rwa [← h12c] at hp
  rcases horb with ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩
  · refine dihedralAct_support s ⟨fun j => by fin_cases j <;> simp [quad] <;> omega,
      by simp only [quad_0, quad_1, quad_2, quad_3]; linarith,
      by simp only [quad_0, quad_2]; exact hpos_mk _ _ (by omega) (by omega) (by omega)⟩
  · refine dihedralAct_support s ⟨fun j => by fin_cases j <;> simp [quad] <;> omega,
      by simp only [quad_0, quad_1, quad_2, quad_3]; linarith,
      by simp only [quad_0, quad_2]; exact hpos_mk _ _ (by omega) (by omega) (by omega)⟩
  · refine dihedralAct_support s ⟨fun j => by fin_cases j <;> simp [quad] <;> omega,
      by simp only [quad_0, quad_1, quad_2, quad_3]; linarith,
      by simp only [quad_0, quad_2]; exact hpos_mk _ _ (by omega) (by omega) (by omega)⟩

private lemma has_diam_entry {n : ℕ} {d : Fin 4 → ℕ} :
    (IsTrigonalTuple n d → ∃ j : Fin 4, d j = 2 * n) ∧
    (∀ k : ℕ, 0 < k → ∀ g : Fin 4 → ℕ,
      ((∃ j : Fin 4, d j = 2 * n) ∧ d ∈ dihedralOrbit (fun j => k * g j) ∧ 4 * n = k * 60 →
        ∃ j : Fin 4, g j = 30)) := by
  refine ⟨?_, fun k hk g ⟨⟨j, hj⟩, ⟨s, hs⟩, hn⟩ => ?_⟩
  · rintro ⟨q, t, rfl, _, _, _, ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩⟩ <;>
      (rcases s with ⟨b, r⟩
       refine ⟨if b then r - 2 else 2 - r, ?_⟩
       cases b <;> simp only [dihedralAct, ↓reduceIte, Bool.false_eq_true,
         show r - (r - 2) = (2 : Fin 4) by abel, show r + (2 - r) = (2 : Fin 4) by abel] <;>
         simp [quad] <;> omega)
  · rw [← hs] at hj; dsimp [dihedralAct] at hj
    exact ⟨if s.1 then s.2 - j else s.2 + j, Nat.eq_of_mul_eq_mul_left hk (by omega)⟩

private lemma tuple_has_distinct {d g : Fin 4 → ℕ} (hd : d ∈ dihedralOrbit g)
    (hg : g 0 ≠ g 1 ∧ g 0 ≠ g 2 ∧ g 0 ≠ g 3 ∧ g 1 ≠ g 2 ∧ g 1 ≠ g 3 ∧ g 2 ≠ g 3) :
    ∀ i j : Fin 4, d i = d j → i = j := by
  obtain ⟨⟨b, s⟩, rfl⟩ := hd
  have hgi : ∀ x y : Fin 4, g x = g y → x = y := fun x y h => by
    fin_cases x <;> fin_cases y <;> simp_all
  intro i j hij
  have he := hgi _ _ hij
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at he
  · exact add_left_cancel he
  · have : -i = -j := add_left_cancel ((sub_eq_add_neg s i).symm.trans (he.trans
      (sub_eq_add_neg s j)))
    exact neg_inj.mp this

private lemma five_families_disjoint {n : ℕ} (hn : 1 ≤ n) (d : Fin 4 → ℕ) :
    ¬ (IsOrthogonalTuple n d ∧ IsTrigonalTuple n d) ∧
    ¬ (IsOrthogonalTuple n d ∧ IsPentInDiskTuple n d) ∧
    ¬ (IsOrthogonalTuple n d ∧ IsPentExtTuple n d) ∧
    ¬ (IsOrthogonalTuple n d ∧ IsHeptExtTuple n d) ∧
    ¬ (IsTrigonalTuple n d ∧ IsPentInDiskTuple n d) ∧
    ¬ (IsTrigonalTuple n d ∧ IsPentExtTuple n d) ∧
    ¬ (IsTrigonalTuple n d ∧ IsHeptExtTuple n d) ∧
    ¬ (IsPentInDiskTuple n d ∧ IsPentExtTuple n d) ∧
    ¬ (IsPentInDiskTuple n d ∧ IsHeptExtTuple n d) ∧
    ¬ (IsPentExtTuple n d ∧ IsHeptExtTuple n d) := by
  have horth_dup : IsOrthogonalTuple n d → d 0 = d 1 ∨ d 0 = d 3 := fun h =>
    h.2.2.2.2.elim (fun h1 => Or.inl h1.1) (fun h2 => Or.inr h2.1)
  have hnot_orth : (∀ i j : Fin 4, d i = d j → i = j) → ¬ IsOrthogonalTuple n d :=
    fun hinj ho => (horth_dup ho).elim (fun h => absurd (congr_arg Fin.val (hinj 0 1 h))
      (by norm_num)) (fun h => absurd (congr_arg Fin.val (hinj 0 3 h)) (by norm_num))
  have htrig_inj : IsTrigonalTuple n d → ∀ i j : Fin 4, d i = d j → i = j := by
    rintro ⟨q, t, rfl, _, ht2, htle, h | h | h⟩ <;>
      exact tuple_has_distinct h (by simp [quad]; omega)
  have hscale_distinct : ∀ {k : ℕ}, 0 < k → ∀ {g : Fin 4 → ℕ},
      g 0 ≠ g 1 ∧ g 0 ≠ g 2 ∧ g 0 ≠ g 3 ∧ g 1 ≠ g 2 ∧ g 1 ≠ g 3 ∧ g 2 ≠ g 3 →
      d ∈ dihedralOrbit (fun j => k * g j) → ∀ i j : Fin 4, d i = d j → i = j :=
    fun {_} hk {_} hg hd => tuple_has_distinct hd ⟨fun h => hg.1 (Nat.eq_of_mul_eq_mul_left hk h),
      fun h => hg.2.1 (Nat.eq_of_mul_eq_mul_left hk h),
      fun h => hg.2.2.1 (Nat.eq_of_mul_eq_mul_left hk h),
      fun h => hg.2.2.2.1 (Nat.eq_of_mul_eq_mul_left hk h),
      fun h => hg.2.2.2.2.1 (Nat.eq_of_mul_eq_mul_left hk h),
      fun h => hg.2.2.2.2.2 (Nat.eq_of_mul_eq_mul_left hk h)⟩
  have hpin_inj : IsPentInDiskTuple n d → ∀ i j : Fin 4, d i = d j → i = j := by
    rintro ⟨h15, g, hg, hd⟩
    have hk : 0 < n / 15 := Nat.div_pos (Nat.le_of_dvd hn h15) (by norm_num)
    simp only [sporadicPentInDisk, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact hscale_distinct hk (by simp [quad]) hd
  have hpex_inj : IsPentExtTuple n d → ∀ i j : Fin 4, d i = d j → i = j := by
    rintro ⟨h15, g, hg, hd⟩
    have hk : 0 < n / 15 := Nat.div_pos (Nat.le_of_dvd hn h15) (by norm_num)
    simp only [sporadicPentExt, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact hscale_distinct hk (by simp [quad]) hd
  have hhex_inj : IsHeptExtTuple n d → ∀ i j : Fin 4, d i = d j → i = j := by
    rintro ⟨h21, g, hg, hd⟩
    have hk : 0 < n / 21 := Nat.div_pos (Nat.le_of_dvd hn h21) (by norm_num)
    simp only [sporadicHeptExt, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact hscale_distinct hk (by simp [quad]) hd
  have horb_mem : ∀ {g₁ g₂ : Fin 4 → ℕ}, d ∈ dihedralOrbit g₁ → d ∈ dihedralOrbit g₂ →
      ∀ j : Fin 4, g₁ j = g₂ 0 ∨ g₁ j = g₂ 1 ∨ g₁ j = g₂ 2 ∨ g₁ j = g₂ 3 :=
    fun h1 h2 j => by
      obtain ⟨s, hs⟩ := dihedralOrbit_trans (dihedralOrbit_symm h1) h2
      rw [← hs]; dsimp [dihedralAct]
      generalize (if s.1 then s.2 - j else s.2 + j) = r
      fin_cases r <;> simp
  have htrig_sum : ∀ {q t : ℕ} {g : Fin 4 → ℕ}, 3 * q = 15 * (n / 15) → 0 < n / 15 →
      2 ≤ t → t + 2 ≤ 2 * q →
      (d ∈ dihedralOrbit (quad t (4 * q - t) (6 * q) (4 * q + t)) ∨
       d ∈ dihedralOrbit (quad (4 * q - t) t (6 * q) (8 * q - t)) ∨
       d ∈ dihedralOrbit (quad (4 * q + t) t (6 * q) (8 * q + t))) →
      (g = quad 12 20 30 24 ∨ g = quad 12 20 36 30 ∨ g = quad 12 24 40 30) →
      d ∉ dihedralOrbit (fun j => n / 15 * g j) := by
    intro q t g hq hk ht2 htle htr hg hd2
    rcases htr with hd1 | hd1 | hd1 <;> rcases hg with rfl | rfl | rfl
    all_goals
      have m0 := horb_mem hd1 hd2 0; have m1 := horb_mem hd1 hd2 1
      have m3 := horb_mem hd1 hd2 3
      simp only [quad_0, quad_1, quad_2, quad_3] at m0 m1 m3; omega
  refine ⟨fun ⟨h1, h2⟩ => hnot_orth (htrig_inj h2) h1,
    fun ⟨h1, h2⟩ => hnot_orth (hpin_inj h2) h1,
    fun ⟨h1, h2⟩ => hnot_orth (hpex_inj h2) h1,
    fun ⟨h1, h2⟩ => hnot_orth (hhex_inj h2) h1,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨htr, h15, g, hg, hd⟩
    have hnk := (Nat.mul_div_cancel' h15).symm
    have hk : 0 < n / 15 := by omega
    obtain ⟨j, hj⟩ := has_diam_entry.1 htr
    obtain ⟨q, t, hnq, _, ht2, htle, horb⟩ := htr
    simp only [sporadicPentInDisk, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact htrig_sum (by omega) hk ht2 htle horb (Or.inl rfl) hd
    · exact htrig_sum (by omega) hk ht2 htle horb (Or.inr (Or.inl rfl)) hd
    · exact htrig_sum (by omega) hk ht2 htle horb (Or.inr (Or.inr rfl)) hd
    · have m := horb_mem (dihedralOrbit_refl d) hd j
      simp only [quad_0, quad_1, quad_2, quad_3] at m; omega
  · rintro ⟨htr, h15, g, hg, hd⟩
    have hnk := (Nat.mul_div_cancel' h15).symm
    obtain ⟨j, hj⟩ := has_diam_entry.1 htr
    have m := horb_mem (dihedralOrbit_refl d) hd j
    simp only [sporadicPentExt, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [quad_0, quad_1, quad_2, quad_3] at m; omega)
  · rintro ⟨htr, h21, g, hg, hd⟩
    have hnk := (Nat.mul_div_cancel' h21).symm
    obtain ⟨j, hj⟩ := has_diam_entry.1 htr
    have m := horb_mem (dihedralOrbit_refl d) hd j
    simp only [sporadicHeptExt, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> (simp only [quad_0, quad_1, quad_2, quad_3] at m; omega)
  · rintro ⟨⟨h15, g1, hg1, hd1⟩, ⟨_, g2, hg2, hd2⟩⟩
    have hnk := (Nat.mul_div_cancel' h15).symm
    have hk : 0 < n / 15 := by omega
    have hmem : ∀ j : Fin 4, g1 j = g2 0 ∨ g1 j = g2 1 ∨ g1 j = g2 2 ∨ g1 j = g2 3 := fun j => by
      rcases horb_mem hd1 hd2 j with h | h | h | h
      · exact Or.inl (Nat.eq_of_mul_eq_mul_left hk h)
      · exact Or.inr (Or.inl (Nat.eq_of_mul_eq_mul_left hk h))
      · exact Or.inr (Or.inr (Or.inl (Nat.eq_of_mul_eq_mul_left hk h)))
      · exact Or.inr (Or.inr (Or.inr (Nat.eq_of_mul_eq_mul_left hk h)))
    have m0 := hmem 0; have m1 := hmem 1; have m2 := hmem 2
    simp only [sporadicPentInDisk, sporadicPentExt, List.mem_cons, List.not_mem_nil,
      or_false] at hg1 hg2
    rcases hg1 with rfl | rfl | rfl | rfl <;> rcases hg2 with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [quad_0, quad_1, quad_2, quad_3] at m0 m1 m2; omega)
  · rintro ⟨⟨h15, g1, hg1, hd1⟩, ⟨h21, g2, hg2, hd2⟩⟩
    have hnk1 := (Nat.mul_div_cancel' h15).symm
    have hnk2 := (Nat.mul_div_cancel' h21).symm
    have m0 := horb_mem hd1 hd2 0
    simp only [sporadicPentInDisk, sporadicHeptExt, List.mem_cons, List.not_mem_nil,
      or_false] at hg1 hg2
    rcases hg1 with rfl | rfl | rfl | rfl <;> rcases hg2 with rfl | rfl | rfl <;>
      (simp only [quad_0, quad_1, quad_2, quad_3] at m0; omega)
  · rintro ⟨⟨h15, g1, hg1, hd1⟩, ⟨h21, g2, hg2, hd2⟩⟩
    have hnk1 := (Nat.mul_div_cancel' h15).symm
    have hnk2 := (Nat.mul_div_cancel' h21).symm
    have m0 := horb_mem hd1 hd2 0
    simp only [sporadicPentExt, sporadicHeptExt, List.mem_cons, List.not_mem_nil,
      or_false] at hg1 hg2
    rcases hg1 with rfl | rfl | rfl | rfl | rfl <;> rcases hg2 with rfl | rfl | rfl <;>
      (simp only [quad_0, quad_1, quad_2, quad_3] at m0; omega)

private lemma families_inDisk_iff {n : ℕ} (hn : 1 ≤ n) (d : Fin 4 → ℕ) :
    (IsTrigonalTuple n d → (InSquareDisk n d ↔
      ∃ q t : ℕ, n = 3 * q ∧ t % 2 = 0 ∧ 2 ≤ t ∧ q ≤ t ∧ t + 2 ≤ 2 * q ∧
        d ∈ dihedralOrbit (quad (4 * q + t) t (6 * q) (8 * q + t)))) ∧
    (IsPentInDiskTuple n d → InSquareDisk n d) ∧
    (IsPentExtTuple n d → ¬ InSquareDisk n d) ∧
    (IsHeptExtTuple n d → ¬ InSquareDisk n d) := by
  have horb_disk : ∀ {g : Fin 4 → ℕ}, d ∈ dihedralOrbit g →
      (InSquareDisk n d ↔ InSquareDisk n g) := fun hg =>
    ⟨fun h => by obtain ⟨s, rfl⟩ := dihedralOrbit_symm hg; exact dihedralAct_inDisk s h,
     fun h => by obtain ⟨s, rfl⟩ := hg; exact dihedralAct_inDisk s h⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨q, t, rfl, hte, ht2, htle, h1 | h2 | h3⟩
    · rw [horb_disk h1]; refine ⟨fun hd => absurd (hd 0).1 (by simp [quad]; omega), ?_⟩
      rintro ⟨q', t', hqq, _, _, _, _, h3'⟩
      have hqe : q' = q := by omega
      rw [hqe] at h3'
      obtain ⟨s, hs⟩ := dihedralOrbit_trans (dihedralOrbit_symm h1) h3'
      have : (quad t (4 * q - t) (6 * q) (4 * q + t)) 0 =
          quad (4 * q + t') t' (6 * q) (8 * q + t') (if s.1 then s.2 - 0 else s.2 + 0) :=
        congr_fun hs.symm 0
      have h1' : (quad t (4 * q - t) (6 * q) (4 * q + t)) 1 =
          quad (4 * q + t') t' (6 * q) (8 * q + t') (if s.1 then s.2 - 1 else s.2 + 1) :=
        congr_fun hs.symm 1
      have qev : ∀ (x₀ x₁ x₂ x₃ : ℕ) (k : Fin 4), quad x₀ x₁ x₂ x₃ k =
          if k.1 = 0 then x₀ else if k.1 = 1 then x₁ else if k.1 = 2 then x₂ else x₃ :=
        fun _ _ _ _ k => by fin_cases k <;> rfl
      rw [qev, qev] at this h1'
      rcases s with ⟨sb, sr⟩; cases sb <;> fin_cases sr <;> (dsimp at this h1'; omega)
    · rw [horb_disk h2]; refine ⟨fun hd => absurd (hd 0).1 (by simp [quad]; omega), ?_⟩
      rintro ⟨q', t', hqq, _, _, _, _, h3'⟩
      have hqe : q' = q := by omega
      rw [hqe] at h3'
      obtain ⟨s, hs⟩ := dihedralOrbit_trans (dihedralOrbit_symm h2) h3'
      have e0 := congr_fun hs.symm 0; have e1 := congr_fun hs.symm 1
      dsimp only [dihedralAct] at e0 e1
      have qev : ∀ (x₀ x₁ x₂ x₃ : ℕ) (k : Fin 4), quad x₀ x₁ x₂ x₃ k =
          if k.1 = 0 then x₀ else if k.1 = 1 then x₁ else if k.1 = 2 then x₂ else x₃ :=
        fun _ _ _ _ k => by fin_cases k <;> rfl
      rw [qev, qev] at e0 e1
      rcases s with ⟨sb, sr⟩; cases sb <;> fin_cases sr <;> (dsimp at e0 e1; omega)
    · rw [horb_disk h3]; refine ⟨fun hd => ⟨q, t, rfl, hte, ht2, ?_, htle, h3⟩, ?_⟩
      · have h0 : 2 * (3 * q) ≤ (4 * q + t) + t := (hd 0).1; omega
      · rintro ⟨q', t', hqq, _, _, hqt', _, h3'⟩
        have hqe : q' = q := by omega
        rw [hqe] at h3'
        have : InSquareDisk (3 * q) (quad (4 * q + t') t' (6 * q) (8 * q + t')) := fun j => by
          fin_cases j <;> simp [quad] <;> omega
        exact (horb_disk h3).mp ((horb_disk h3').mpr this)
  · rintro ⟨h15, g, hg, hd⟩
    have hnk := (Nat.mul_div_cancel' h15).symm
    rw [horb_disk hd]
    simp only [sporadicPentInDisk, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> (intro j; fin_cases j <;> simp [quad] <;> omega)
  · rintro ⟨h15, g, hg, hd⟩ hdisk
    have hnk := (Nat.mul_div_cancel' h15).symm
    have h0 := ((horb_disk hd).mp hdisk 0).1
    simp only [sporadicPentExt, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · have : 2 * n ≤ n / 15 * 4 + n / 15 * 12 := h0; omega
    · have : 2 * n ≤ n / 15 * 4 + n / 15 * 12 := h0; omega
    · have : 2 * n ≤ n / 15 * 4 + n / 15 * 16 := h0; omega
    · have : 2 * n ≤ n / 15 * 8 + n / 15 * 20 := h0; omega
    · have : 2 * n ≤ n / 15 * 8 + n / 15 * 20 := h0; omega
  · rintro ⟨h21, g, hg, hd⟩ hdisk
    have hnk := (Nat.mul_div_cancel' h21).symm
    have h0 := ((horb_disk hd).mp hdisk 0).1
    simp only [sporadicHeptExt, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · have : 2 * n ≤ n / 21 * 12 + n / 21 * 24 := h0; omega
    · have : 2 * n ≤ n / 21 * 12 + n / 21 * 24 := h0; omega
    · have : 2 * n ≤ n / 21 * 12 + n / 21 * 28 := h0; omega

private lemma neg_root_four_mul (M s : ℕ) (hM : 0 < M) :
    -root (4 * M) (s : ℤ) = root (4 * M) (((s + 2 * M) % (4 * M) : ℕ) : ℤ) := by
  have hM2 : 0 < 2 * M := by omega
  rw [show 4 * M = 2 * (2 * M) by ring1, ← root_add_half hM2]
  refine (root_eq_iff (by omega) _ _).mpr ⟨((s + 2 * M) / (4 * M) : ℕ), ?_⟩
  have hz : (((s + 2 * M) % (4 * M) : ℕ) : ℤ) +
      ((4 * M : ℕ) : ℤ) * (((s + 2 * M) / (4 * M) : ℕ) : ℤ) =
      ((s + 2 * M : ℕ) : ℤ) := by exact_mod_cast mod_add_div (s + 2 * M) (4 * M)
  push_cast at hz ⊢
  rw [show (2 : ℤ) * (2 * (M : ℤ)) = 4 * (M : ℤ) by ring1]; linear_combination -hz

private lemma sporadic_pm_extract {n M : ℕ} {a : Fin 4 → ℕ} {w : ℂ} {S : Finset ℕ}
    (c₀ c₁ c₂ c₃ b₀ b₁ b₂ b₃ : ℕ) (hn : 1 ≤ n) (hM : 0 < M) (hModd : M % 2 = 1)
    (ha : ∀ j : Fin 4, 1 ≤ a j ∧ a j < 4 * n)
    (hordc : 0 < c₀ ∧ c₀ < c₁ ∧ c₁ < c₂ ∧ c₂ < c₃ ∧ c₃ < 2 * M)
    (hordb : 0 < b₀ ∧ b₀ < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < 2 * M)
    (hcopc : Nat.gcd c₀ (Nat.gcd c₁ (Nat.gcd c₂ (Nat.gcd c₃ M))) = 1)
    (hcopb : Nat.gcd b₀ (Nat.gcd b₁ (Nat.gcd b₂ (Nat.gcd b₃ M))) = 1)
    (hw : w = 1 ∨ w = -1)
    (h1 : ∀ p ∈ univ.filter (fun p : Fin 4 × Bool => a p.1 ≠ 2 * n), ∃ s ∈ S,
      root (8 * n) (if p.2 then -(a p.1 : ℤ) else (a p.1 : ℤ)) = w * root (4 * M) (s : ℤ))
    (h2 : ∀ s ∈ S, ∃ p ∈ univ.filter (fun p : Fin 4 × Bool => a p.1 ≠ 2 * n),
      root (8 * n) (if p.2 then -(a p.1 : ℤ) else (a p.1 : ℤ)) = w * root (4 * M) (s : ℤ))
    (hc_fwd : ∀ s ∈ S, s ∈ ({c₀, c₁, c₂, c₃,
      4 * M - c₃, 4 * M - c₂, 4 * M - c₁, 4 * M - c₀} : Finset ℕ))
    (hc_bwd : ∀ s ∈ ({c₀, c₁, c₂, c₃} : Finset ℕ), s ≠ M → s ∈ S)
    (hb_fwd : ∀ s ∈ S, (s + 2 * M) % (4 * M) ∈ ({b₀, b₁, b₂, b₃,
      4 * M - b₃, 4 * M - b₂, 4 * M - b₁, 4 * M - b₀} : Finset ℕ))
    (hb_bwd : ∀ s ∈ ({b₀, b₁, b₂, b₃} : Finset ℕ), s ≠ M →
      (s + 2 * M) % (4 * M) ∈ S ∧ ((s + 2 * M) % (4 * M) + 2 * M) % (4 * M) = s)
    (hmid : ((c₀ = M ∨ c₁ = M ∨ c₂ = M ∨ c₃ = M) ∨ (b₀ = M ∨ b₁ = M ∨ b₂ = M ∨ b₃ = M)) →
      ∃ j : Fin 4, a j = 2 * n) :
    M ∣ n ∧ (({a 0, a 1, a 2, a 3} : Finset ℕ) =
        {n / M * (2 * b₀), n / M * (2 * b₁), n / M * (2 * b₂), n / M * (2 * b₃)} ∨
      ({a 0, a 1, a 2, a 3} : Finset ℕ) =
        {n / M * (2 * c₀), n / M * (2 * c₁), n / M * (2 * c₂), n / M * (2 * c₃)}) := by
  rcases hw with rfl | rfl
  · obtain ⟨hMd, hs⟩ := sporadic_set_extract (M := M) (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
      hn hM hModd ha hordc hcopc
      (fun p hp => by
        obtain ⟨s, hsS, hr⟩ := h1 p (mem_filter.mpr ⟨mem_univ _, hp⟩)
        rw [one_mul] at hr; exact ⟨s, hc_fwd s hsS, hr⟩)
      (fun s hs hne => by
        obtain ⟨p, hp, hr⟩ := h2 s (hc_bwd s hs hne)
        rw [one_mul] at hr; exact ⟨p, (mem_filter.mp hp).2, hr⟩)
      (fun hm => hmid (Or.inl hm))
    exact ⟨hMd, Or.inr hs⟩
  · obtain ⟨hMd, hs⟩ := sporadic_set_extract (M := M) (c₀ := b₀) (c₁ := b₁) (c₂ := b₂) (c₃ := b₃)
      hn hM hModd ha hordb hcopb
      (fun p hp => by
        obtain ⟨s, hsS, hr⟩ := h1 p (mem_filter.mpr ⟨mem_univ _, hp⟩)
        rw [neg_one_mul, neg_root_four_mul M s hM] at hr
        exact ⟨(s + 2 * M) % (4 * M), hb_fwd s hsS, hr⟩)
      (fun s hs hne => by
        obtain ⟨hS, hinv⟩ := hb_bwd s hs hne
        obtain ⟨p, hp, hr⟩ := h2 _ hS
        rw [neg_one_mul, neg_root_four_mul M _ hM, hinv] at hr
        exact ⟨p, (mem_filter.mp hp).2, hr⟩)
      (fun hm => hmid (Or.inr hm))
    exact ⟨hMd, Or.inl hs⟩

private lemma support_hept_orbits {n : ℕ} {d a : Fin 4 → ℕ} {w : ℂ}
    (hn : 1 ≤ n) (ha0 : a 0 = d 0) (ha1 : a 1 = 4 * n - d 1)
    (ha2 : a 2 = d 2) (ha3 : a 3 = 4 * n - d 3)
    (hbd1 : d 1 < 4 * n) (hbd3 : d 3 < 4 * n)
    (hd02 : d 0 + d 2 < 4 * n) (hd13 : d 1 + d 3 < 4 * n)
    (ha : ∀ j : Fin 4, 1 ≤ a j ∧ a j < 4 * n) (hwpm : w = 1 ∨ w = -1)
    (h1 : ∀ p ∈ univ.filter (fun p : Fin 4 × Bool => a p.1 ≠ 2 * n),
      ∃ s ∈ ({6, 7, 12, 18, 24, 30, 35, 36} : Finset ℕ),
      root (8 * n) (if p.2 then -(a p.1 : ℤ) else (a p.1 : ℤ)) = w * root 42 (s : ℤ))
    (h2 : ∀ s ∈ ({6, 7, 12, 18, 24, 30, 35, 36} : Finset ℕ),
      ∃ p ∈ univ.filter (fun p : Fin 4 × Bool => a p.1 ≠ 2 * n),
      root (8 * n) (if p.2 then -(a p.1 : ℤ) else (a p.1 : ℤ)) = w * root 42 (s : ℤ)) :
    IsHeptExtTuple n d := by
  have h42 : ∀ s : ℕ, root 42 (s : ℤ) = root 84 ((2 * s : ℕ) : ℤ) := fun s => by
    simpa [Nat.cast_mul] using (root_mul_left (by norm_num : (2 : ℕ) ≠ 0) 42 s).symm
  let S84 : Finset ℕ := {12, 14, 24, 36, 48, 60, 70, 72}
  obtain ⟨h21, hset⟩ := sporadic_pm_extract (M := 21) (S := S84) 12 14 24 36 6 18 28 30
    hn (by norm_num) (by norm_num) ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hwpm
    (fun p hp => by
      obtain ⟨s, hs, hr⟩ := h1 p hp; rw [h42] at hr; refine ⟨2 * s, ?_, hr⟩
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [S84])
    (fun s hs => by
      have hs' : s / 2 ∈ ({6, 7, 12, 18, 24, 30, 35, 36} : Finset ℕ) ∧ 2 * (s / 2) = s := by
        simp only [S84, mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      obtain ⟨p, hp, hr⟩ := h2 (s / 2) hs'.1
      rw [h42, hs'.2] at hr; exact ⟨p, hp, hr⟩)
    (fun s hs => by
      simp only [S84, mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun s hs _ => by
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp [S84])
    (fun s hs => by
      simp only [S84, mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun s hs _ => by
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp [S84])
    (by norm_num)
  obtain ⟨k, hnk⟩ := h21
  have hkd : n / 21 = k := by rw [hnk, Nat.mul_div_cancel_left k (by norm_num)]
  rw [hkd] at hset
  have h4n84 : 4 * n = 84 * k := by omega
  have horb := four_set_to_orbits (N := 84 * k) (d := d) (a := a)
    (y₀ := k * 12) (y₁ := k * 36) (y₂ := k * 56) (y₃ := k * 60)
    ha0 (by omega) ha2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (hset.imp id fun hs => by
      rw [hs, show k * (2 * 12) = 84 * k - k * 60 by omega,
        show k * (2 * 14) = 84 * k - k * 56 by omega,
        show k * (2 * 24) = 84 * k - k * 36 by omega,
        show k * (2 * 36) = 84 * k - k * 12 by omega])
  rw [show 84 * k - k * 56 = k * 28 by omega, show 84 * k - k * 60 = k * 24 by omega,
    show 84 * k - k * 36 = k * 48 by omega] at horb
  have hsc : ∀ c0 c1 c2 c3 : ℕ, quad (k * c0) (k * c1) (k * c2) (k * c3) =
      fun j => k * quad c0 c1 c2 c3 j := fun _ _ _ _ =>
    funext fun j => by fin_cases j <;> simp [quad]
  simp only [hsc] at horb
  refine ⟨⟨k, hnk⟩, ?_⟩; rw [hkd]
  rcases horb with h | h | h
  · exact ⟨quad 12 24 36 28, by simp [sporadicHeptExt], dihedralOrbit_trans h
      (dihedralOrbit_scale k ⟨(true, 0), funext fun j => by fin_cases j <;> rfl⟩)⟩
  · exact ⟨quad 12 24 56 48, by simp [sporadicHeptExt], dihedralOrbit_trans h
      (dihedralOrbit_scale k ⟨(true, 0), funext fun j => by fin_cases j <;> rfl⟩)⟩
  · exact ⟨quad 12 28 60 48, by simp [sporadicHeptExt], dihedralOrbit_trans h
      (dihedralOrbit_scale k ⟨(true, 0), funext fun j => by fin_cases j <;> rfl⟩)⟩

private lemma support_pent_orbits {n : ℕ} {d a : Fin 4 → ℕ} {w : ℂ} {S : Finset ℕ}
    (hn : 1 ≤ n) (ha0 : a 0 = d 0) (ha1 : a 1 = 4 * n - d 1)
    (ha2 : a 2 = d 2) (ha3 : a 3 = 4 * n - d 3)
    (hbd1 : d 1 < 4 * n) (hbd3 : d 3 < 4 * n)
    (hd02 : d 0 + d 2 < 4 * n) (hd13 : d 1 + d 3 < 4 * n)
    (ha : ∀ j : Fin 4, 1 ≤ a j ∧ a j < 4 * n) (hwpm : w = 1 ∨ w = -1)
    (hsz6 : (univ.filter (fun p : Fin 4 × Bool => a p.1 ≠ 2 * n)).card = 6 →
      ∃ j₀ : Fin 4, a j₀ = 2 * n)
    (hScase : ((univ.filter (fun p : Fin 4 × Bool => a p.1 ≠ 2 * n)).card = 6 ∧
        S = {10, 12, 24, 36, 48, 50}) ∨
      ((univ.filter (fun p : Fin 4 × Bool => a p.1 ≠ 2 * n)).card = 8 ∧
        (S = {10, 12, 14, 26, 34, 46, 48, 50} ∨ S = {2, 10, 22, 24, 36, 38, 50, 58})))
    (h1 : ∀ p ∈ univ.filter (fun p : Fin 4 × Bool => a p.1 ≠ 2 * n), ∃ s ∈ S,
      root (8 * n) (if p.2 then -(a p.1 : ℤ) else (a p.1 : ℤ)) = w * root 60 (s : ℤ))
    (h2 : ∀ s ∈ S, ∃ p ∈ univ.filter (fun p : Fin 4 × Bool => a p.1 ≠ 2 * n),
      root (8 * n) (if p.2 then -(a p.1 : ℤ) else (a p.1 : ℤ)) = w * root 60 (s : ℤ)) :
    IsPentInDiskTuple n d ∨ IsPentExtTuple n d := by
  have hsc : ∀ k c0 c1 c2 c3 : ℕ, quad (k * c0) (k * c1) (k * c2) (k * c3) =
      fun j => k * quad c0 c1 c2 c3 j := fun _ _ _ _ _ =>
    funext fun j => by fin_cases j <;> simp [quad]
  have hfl : ∀ k c0 c1 c2 c3 : ℕ, d ∈ dihedralOrbit (fun j => k * quad c0 c3 c2 c1 j) →
      d ∈ dihedralOrbit (fun j => k * quad c0 c1 c2 c3 j) := fun k _ _ _ _ h =>
    dihedralOrbit_trans h (dihedralOrbit_scale k
      ⟨(true, 0), funext fun j => by fin_cases j <;> rfl⟩)
  rcases hScase with ⟨hI6, rfl⟩ | ⟨_, rfl | rfl⟩
  · obtain ⟨h15, hs⟩ := sporadic_pm_extract (M := 15) 10 12 15 24 6 15 18 20
      hn (by norm_num) (by norm_num) ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hwpm h1 h2
      (fun s hs => by
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (fun s hs hne => by
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl <;> [norm_num; norm_num; exact absurd rfl hne;
          norm_num])
      (fun s hs => by
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (fun s hs hne => by
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl <;> [norm_num; exact absurd rfl hne; norm_num;
          norm_num])
      (fun _ => hsz6 hI6)
    obtain ⟨k, hnk⟩ := h15
    have hkd : n / 15 = k := by rw [hnk, Nat.mul_div_cancel_left k (by norm_num)]
    rw [hkd] at hs
    have horb := four_set_to_orbits (N := 4 * n) (d := d) (a := a)
      (y₀ := k * 12) (y₁ := k * 30) (y₂ := k * 36) (y₃ := k * 40)
      ha0 (by clear hsz6; omega) ha2 (by clear hsz6; omega) (by clear hsz6; omega)
      (by clear hsz6; omega) (by clear hsz6; omega) (by clear hsz6; omega) (by clear hsz6; omega)
      (hs.imp id fun h => by
        have e1 : k * (2 * 10) = 4 * n - k * 40 := by clear hsz6; omega
        have e2 : k * (2 * 12) = 4 * n - k * 36 := by clear hsz6; omega
        have e4 : k * (2 * 24) = 4 * n - k * 12 := by clear hsz6; omega
        rw [h, e1, e2, e4]
        exact congr_arg _ (congr_arg _ (congr_arg (insert · _) (by clear hsz6; omega))))
    rw [show 4 * n - k * 36 = k * 24 by clear hsz6; omega,
      show 4 * n - k * 40 = k * 20 by clear hsz6; omega,
      show 4 * n - k * 30 = k * 30 by clear hsz6; omega] at horb
    simp only [hsc] at horb
    left; refine ⟨⟨k, hnk⟩, ?_⟩; rw [hkd]
    rcases horb with h | h | h
    · exact ⟨quad 12 20 30 24, by simp [sporadicPentInDisk], hfl k _ _ _ _ h⟩
    · exact ⟨quad 12 20 36 30, by simp [sporadicPentInDisk], hfl k _ _ _ _ h⟩
    · exact ⟨quad 12 24 40 30, by simp [sporadicPentInDisk], hfl k _ _ _ _ h⟩
  · obtain ⟨h15, hs⟩ := sporadic_pm_extract (M := 15) 10 12 14 26 4 16 18 20
      hn (by norm_num) (by norm_num) ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hwpm h1 h2
      (fun s hs => by
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (fun s hs _ => by
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl <;> norm_num)
      (fun s hs => by
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (fun s hs _ => by
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl <;> norm_num)
      (by norm_num)
    obtain ⟨k, hnk⟩ := h15
    have hkd : n / 15 = k := by rw [hnk, Nat.mul_div_cancel_left k (by norm_num)]
    rw [hkd] at hs
    have h15 : 15 ∣ n := ⟨k, hnk⟩
    have horb := four_set_to_orbits (N := 4 * n) (d := d) (a := a)
      (y₀ := k * 8) (y₁ := k * 32) (y₂ := k * 36) (y₃ := k * 40)
      ha0 (by clear hsz6; omega) ha2 (by clear hsz6; omega) (by clear hsz6; omega)
      (by clear hsz6; omega) (by clear hsz6; omega) (by clear hsz6; omega) (by clear hsz6; omega)
      (hs.imp id fun h => by
        rw [h, show k * (2 * 10) = 4 * n - k * 40 by clear hsz6; omega,
          show k * (2 * 12) = 4 * n - k * 36 by clear hsz6; omega,
          show k * (2 * 14) = 4 * n - k * 32 by clear hsz6; omega,
          show k * (2 * 26) = 4 * n - k * 8 by clear hsz6; omega])
    rw [show 4 * n - k * 36 = k * 24 by omega, show 4 * n - k * 40 = k * 20 by omega,
      show 4 * n - k * 32 = k * 28 by omega] at horb
    simp only [hsc] at horb
    rcases horb with h | h | h
    · exact Or.inr ⟨h15, quad 8 20 32 24, by simp [sporadicPentExt], hkd.symm ▸ hfl k _ _ _ _ h⟩
    · exact Or.inr ⟨h15, quad 8 20 36 28, by simp [sporadicPentExt], hkd.symm ▸ hfl k _ _ _ _ h⟩
    · exact Or.inl ⟨h15, quad 8 24 40 28, by simp [sporadicPentInDisk], hkd.symm ▸ hfl k _ _ _ _ h⟩
  · obtain ⟨h15, hs⟩ := sporadic_pm_extract (M := 15) 2 10 22 24 6 8 20 28
      hn (by norm_num) (by norm_num) ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hwpm h1 h2
      (fun s hs => by
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (fun s hs _ => by
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl <;> norm_num)
      (fun s hs => by
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (fun s hs _ => by
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl <;> norm_num)
      (by norm_num)
    obtain ⟨k, hnk⟩ := h15
    have hkd : n / 15 = k := by rw [hnk, Nat.mul_div_cancel_left k (by norm_num)]
    rw [hkd] at hs
    have h15 : 15 ∣ n := ⟨k, hnk⟩
    have horb := four_set_to_orbits (N := 4 * n) (d := d) (a := a)
      (y₀ := k * 4) (y₁ := k * 20) (y₂ := k * 44) (y₃ := k * 48)
      ha0 (by clear hsz6; omega) ha2 (by clear hsz6; omega) (by clear hsz6; omega)
      (by clear hsz6; omega) (by clear hsz6; omega) (by clear hsz6; omega) (by clear hsz6; omega)
      (hs.symm.imp id fun h => by
        rw [h, show k * (2 * 6) = 4 * n - k * 48 by clear hsz6; omega,
          show k * (2 * 8) = 4 * n - k * 44 by clear hsz6; omega,
          show k * (2 * 20) = 4 * n - k * 20 by clear hsz6; omega,
          show k * (2 * 28) = 4 * n - k * 4 by clear hsz6; omega])
    rw [show 4 * n - k * 44 = k * 16 by omega, show 4 * n - k * 48 = k * 12 by omega,
      show 4 * n - k * 20 = k * 40 by omega] at horb
    simp only [hsc] at horb
    right; refine ⟨h15, ?_⟩; rw [hkd]
    rcases horb with h | h | h
    · exact ⟨quad 4 12 20 16, by simp [sporadicPentExt], hfl k _ _ _ _ h⟩
    · exact ⟨quad 4 12 44 40, by simp [sporadicPentExt], hfl k _ _ _ _ h⟩
    · exact ⟨quad 4 16 48 40, by simp [sporadicPentExt], hfl k _ _ _ _ h⟩

private lemma dvd_sixty_of_bounds {L : ℕ} (hLpos : 0 < L)
    (hpr : ∀ p₀ : ℕ, p₀.Prime → p₀ ∣ L → p₀ = 2 ∨ p₀ = 3 ∨ p₀ = 5)
    (hno_pow : ¬ 8 ∣ L ∧ ¬ 9 ∣ L ∧ ¬ 25 ∣ L) : L ∣ 60 := by
  have hsplit_p : ∀ m p₀ b : ℕ, 0 < m → p₀.Prime → ¬ p₀ ^ (b + 1) ∣ m →
      ∃ m' : ℕ, 0 < m' ∧ ¬ p₀ ∣ m' ∧ m' ∣ m ∧ m ∣ p₀ ^ b * m' :=
    fun m p₀ b hm hp₀ hnb => by
      by_cases hd : p₀ ∣ m
      · obtain ⟨α, m', _, hm', hmm, hnd⟩ := extract_prime_pow hm hp₀ hd
        have hαb : α ≤ b := by
          by_contra hgt
          exact hnb (hmm ▸ dvd_mul_of_dvd_left (pow_dvd_pow p₀ (by omega)) m')
        exact ⟨m', hm', hnd, ⟨p₀ ^ α, by rw [hmm, mul_comm]⟩,
          hmm ▸ Nat.mul_dvd_mul_right (pow_dvd_pow p₀ hαb) m'⟩
      · exact ⟨m, hm, hd, dvd_rfl, dvd_mul_of_dvd_right dvd_rfl _⟩
  obtain ⟨m1, hm1, hn2, h1L, hd1⟩ := hsplit_p L 2 2 hLpos prime_two hno_pow.1
  obtain ⟨m2, hm2, hn3, h21, hd2⟩ := hsplit_p m1 3 1 hm1 prime_three
    (fun h => hno_pow.2.1 (dvd_trans h h1L))
  obtain ⟨m3, hm3, hn5, h32, hd3⟩ := hsplit_p m2 5 1 hm2 prime_five
    (fun h => hno_pow.2.2 (dvd_trans h (dvd_trans h21 h1L)))
  have hm31 : m3 = 1 := by
    by_contra hne1
    obtain ⟨p₀, hp₀, hpm3⟩ := Nat.exists_prime_and_dvd hne1
    rcases hpr p₀ hp₀ (dvd_trans hpm3 (dvd_trans h32 (dvd_trans h21 h1L))) with rfl | rfl | rfl
    · exact hn2 (dvd_trans hpm3 (dvd_trans h32 h21))
    · exact hn3 (dvd_trans hpm3 h32)
    · exact hn5 hpm3
  rw [hm31, mul_one, pow_one] at hd3; rw [pow_one] at hd2
  exact dvd_trans hd1 (Nat.mul_dvd_mul_left (2 ^ 2)
    (dvd_trans hd2 (Nat.mul_dvd_mul_left 3 hd3)))

private lemma pairFree_gcd_reduce {M : ℕ} (hM : 0 < M) (I : Finset (Fin 4 × Bool))
    (ex : Fin 4 × Bool → ℤ) (hex_neg : ∀ p ∈ I, ex (p.1, !p.2) = -ex p) :
    ∃ L : ℕ, 0 < L ∧ L ∣ M ∧ ∃ r : Fin 4 × Bool → ℤ,
      (∀ p ∈ I, root L (r p) = root M (ex p)) ∧
      (∀ p ∈ I, r (p.1, !p.2) = -r p) ∧
      (∀ p₀ : ℕ, p₀.Prime → p₀ ∣ L → ∃ p ∈ I, ¬ (p₀ : ℤ) ∣ r p) := by
  have hlgcd : ∀ l : List (Fin 4 × Bool),
      let gl := l.foldr (fun p acc => Nat.gcd (ex p).natAbs acc) M
      gl ∣ M ∧ (∀ p ∈ l, (gl : ℤ) ∣ ex p) ∧
        (∀ c : ℕ, c ∣ M → (∀ p ∈ l, (c : ℤ) ∣ ex p) → c ∣ gl) := by
    intro l; induction l with
    | nil => exact ⟨dvd_rfl, fun _ h => absurd h List.not_mem_nil, fun _ hc _ => hc⟩
    | cons hd tl ih =>
      refine ⟨dvd_trans (Nat.gcd_dvd_right _ _) ih.1, fun p hp => ?_, fun c hc hcl => ?_⟩
      · rcases List.mem_cons.mp hp with rfl | htl
        · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
        · exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) (ih.2.1 p htl)
      · exact Nat.dvd_gcd (Int.natCast_dvd.mp (hcl hd List.mem_cons_self))
          (ih.2.2 c hc fun p hp => hcl p (List.mem_cons_of_mem hd hp))
  let g := I.toList.foldr (fun p acc => Nat.gcd (ex p).natAbs acc) M
  have hg_props := hlgcd I.toList
  have hg8 : g ∣ M := hg_props.1
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hg8 hM
  have hgex : ∀ p ∈ I, (g : ℤ) ∣ ex p := fun p hp => hg_props.2.1 p (mem_toList.mpr hp)
  have hg_univ : ∀ c : ℕ, c ∣ M → (∀ p ∈ I, (c : ℤ) ∣ ex p) → c ∣ g :=
    fun c hc hcl => hg_props.2.2 c hc fun p hp => hcl p (mem_toList.mp hp)
  let L := M / g
  have h8n : M = g * L := (Nat.mul_div_cancel' hg8).symm
  have hLpos : 0 < L := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h8n; omega
  let r : Fin 4 × Bool → ℤ := fun p => ex p / (g : ℤ)
  refine ⟨L, hLpos, ⟨g, by rw [h8n, mul_comm]⟩, r, fun p hp => ?_, fun p hp => ?_,
    fun p₀ hp₀ hpL => ?_⟩
  · have hmul : (g : ℤ) * r p = ex p := Int.mul_ediv_cancel' (hgex p hp)
    calc root L (r p) = root (g * L) ((g : ℤ) * r p) :=
          (root_mul_left hgpos.ne' L (r p)).symm
      _ = root M (ex p) := by rw [← h8n, hmul]
  · dsimp only [r]; rw [hex_neg p hp, Int.neg_ediv_of_dvd (hgex p hp)]
  · by_contra hall; push Not at hall
    have hgp8 : g * p₀ ∣ M := by rw [h8n]; exact Nat.mul_dvd_mul_left g hpL
    have hgpex : ∀ p ∈ I, ((g * p₀ : ℕ) : ℤ) ∣ ex p := fun p hp => by
      obtain ⟨m, hm⟩ := hall p hp
      refine ⟨m, ?_⟩
      rw [show ex p = (g : ℤ) * r p from (Int.mul_ediv_cancel' (hgex p hp)).symm, hm]
      push_cast; ring1
    have hle := Nat.le_of_dvd hgpos (hg_univ (g * p₀) hgp8 hgpex)
    have := lt_mul_of_one_lt_right hgpos hp₀.one_lt
    omega

private lemma square_support_five_seven {n : ℕ} (hn : 1 ≤ n) {d a : Fin 4 → ℕ}
    (ha0 : a 0 = d 0) (ha1 : a 1 = 4 * n - d 1) (ha2 : a 2 = d 2) (ha3 : a 3 = 4 * n - d 3)
    (hbd1 : d 1 < 4 * n) (hbd3 : d 3 < 4 * n)
    (hd02 : d 0 + d 2 < 4 * n) (hd13 : d 1 + d 3 < 4 * n)
    (habd : ∀ j : Fin 4, 1 ≤ a j ∧ a j < 4 * n ∧ a j % 2 = d 0 % 2)
    (hpfI : PairFree (fun p : Fin 4 × Bool =>
      root (8 * n) (if p.2 then -(a p.1 : ℤ) else (a p.1 : ℤ)))
      (univ.filter (fun p : Fin 4 × Bool => a p.1 ≠ 2 * n)))
    (hsumI : ∑ p ∈ univ.filter (fun p : Fin 4 × Bool => a p.1 ≠ 2 * n),
      root (8 * n) (if p.2 then -(a p.1 : ℤ) else (a p.1 : ℤ)) = 0)
    (hsz68 : (univ.filter (fun p : Fin 4 × Bool => a p.1 ≠ 2 * n)).card = 6 ∨
      (univ.filter (fun p : Fin 4 × Bool => a p.1 ≠ 2 * n)).card = 8)
    (hsz6 : (univ.filter (fun p : Fin 4 × Bool => a p.1 ≠ 2 * n)).card = 6 →
      ∃ j₀ : Fin 4, a j₀ = 2 * n)
    (htc : ¬ HasThreeCycle (fun p : Fin 4 × Bool =>
      root (8 * n) (if p.2 then -(a p.1 : ℤ) else (a p.1 : ℤ)))
      (univ.filter (fun p : Fin 4 × Bool => a p.1 ≠ 2 * n))) :
    IsPentInDiskTuple n d ∨ IsPentExtTuple n d ∨ IsHeptExtTuple n d := by
  let ex : Fin 4 × Bool → ℤ := fun p => if p.2 then -(a p.1 : ℤ) else (a p.1 : ℤ)
  let u : Fin 4 × Bool → ℂ := fun p => root (8 * n) (ex p)
  let τ : Fin 4 × Bool → Fin 4 × Bool := fun p => (p.1, !p.2)
  let I : Finset (Fin 4 × Bool) := univ.filter (fun p => a p.1 ≠ 2 * n)
  have hτm : ∀ p ∈ I, τ p ∈ I := fun _ hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
  have hτi : ∀ p ∈ I, τ (τ p) = p := fun ⟨_, b⟩ _ => by cases b <;> rfl
  have hτf : ∀ p ∈ I, τ p ≠ p := fun ⟨_, b⟩ _ h => by
    have := congr_arg Prod.snd h; cases b <;> simp [τ] at this
  obtain ⟨L, hLpos, _, r, hur, hτr, hess⟩ := pairFree_gcd_reduce (M := 8 * n)
    (by omega) I ex (fun p _ => by dsimp only [ex]; cases p.2 <;> simp)
  have hpfL : PairFree (fun p => root L (r p)) I := fun p hp q hq h =>
    hpfI p hp q hq (by dsimp only; rw [← hur p hp, ← hur q hq]; exact h)
  have hsumL : ∑ p ∈ I, root L (r p) = 0 := (sum_congr rfl fun p hp => hur p hp).trans hsumI
  have hntcL : ¬ HasThreeCycle (fun p => root L (r p)) I := fun ⟨hc, T, hTs, hT3, hT0⟩ =>
    htc ⟨hc, T, hTs, hT3, (sum_congr rfl fun p hp => (hur p (hTs hp)).symm).trans hT0⟩
  have hno_pow : ¬ 8 ∣ L ∧ ¬ 9 ∣ L ∧ ¬ 25 ∣ L ∧ ¬ 49 ∣ L :=
    ⟨fun h => pairFree_higher_pow_elim hLpos hpfL hsz68 hsumL hτm hτi hτr hntcL
        prime_two (Or.inl ⟨rfl, rfl⟩) (hess 2 prime_two (dvd_trans (by norm_num) h)) h,
     fun h => pairFree_higher_pow_elim hLpos hpfL hsz68 hsumL hτm hτi hτr hntcL
        prime_three (Or.inr ⟨by norm_num, rfl⟩)
        (hess 3 prime_three (dvd_trans (by norm_num) h)) h,
     fun h => pairFree_higher_pow_elim hLpos hpfL hsz68 hsumL hτm hτi hτr hntcL
        prime_five (Or.inr ⟨by norm_num, rfl⟩)
        (hess 5 prime_five (dvd_trans (by norm_num) h)) h,
     fun h => pairFree_higher_pow_elim hLpos hpfL hsz68 hsumL hτm hτi hτr hntcL
        prime_seven (Or.inr ⟨by norm_num, rfl⟩)
        (hess 7 prime_seven (dvd_trans (by norm_num) h)) h⟩
  by_cases h7 : 7 ∣ L
  · right; right
    obtain ⟨_, w, hwpm, h1, h2⟩ := pairFree_seven_classify hLpos hpfL hsz68 hsumL
      hτm hτi hτf hτr hntcL h7 hno_pow.2.2.2 (hess 7 prime_seven h7)
    exact support_hept_orbits hn ha0 ha1 ha2 ha3 hbd1 hbd3 hd02 hd13
      (fun j => ⟨(habd j).1, (habd j).2.1⟩) hwpm
      (fun p hp => by obtain ⟨s, hs, hr⟩ := h1 p hp; rw [hur p hp] at hr; exact ⟨s, hs, hr⟩)
      (fun s hs => by obtain ⟨p, hp, hr⟩ := h2 s hs; rw [hur p hp] at hr; exact ⟨p, hp, hr⟩)
  · have hL60 : L ∣ 60 := dvd_sixty_of_bounds hLpos
      (fun p₀ hp₀ hpL => by
        rcases pairFree_prime_pow_elim hLpos hpfL hsz68 hsumL hτm hτi hτr hntcL
          hp₀ hpL (hess p₀ hp₀ hpL) with h | h | h | rfl
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd hpL h7)
      ⟨hno_pow.1, hno_pow.2.1, hno_pow.2.2.1⟩
    obtain ⟨q60, hq60⟩ := hL60
    let s60 : Fin 4 × Bool → ℤ := fun p => (q60 : ℤ) * r p
    have hq60_ne : q60 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hq60; norm_num at hq60
    have hus60 : ∀ p ∈ I, root 60 (s60 p) = u p := fun p hp => by
      rw [hq60, mul_comm L q60, root_mul_left hq60_ne]; exact hur p hp
    have hno15 : ∀ p ∈ I, ¬ (15 : ℤ) ∣ s60 p := fun p hp ⟨m, hm⟩ => by
      have h4 : root 60 (s60 p * (4 : ℕ)) = 1 :=
        (root_eq_one_iff (by norm_num) _).mpr ⟨m, by push_cast; linarith⟩
      rw [← root_pow (a := s60 p) (m := 4), hus60 p hp, root_pow,
        root_eq_one_iff (by omega)] at h4
      obtain ⟨c, hc⟩ := h4
      rcases p with ⟨pj, pb⟩
      have bp := habd pj; have hpa : a pj ≠ 2 * n := (mem_filter.mp hp).2
      have hlin : ∀ (x : ℕ) (z : ℤ), 1 ≤ x → x < 4 * n → x ≠ 2 * n →
          (x : ℤ) * 4 ≠ 8 * (n : ℤ) * z := fun x z hx1 hx2 hxn he => by
        have hz1 : z ≠ 1 := fun e => hxn (by rw [e] at he; omega)
        rcases lt_or_gt_of_ne hz1 with hlt | hgt
        · linarith [mul_le_mul_of_nonneg_left (show z ≤ 0 by omega) (show (0 : ℤ) ≤ 8 * n by omega)]
        · linarith [mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ z by omega)
            (show (0 : ℤ) ≤ 8 * n by omega)]
      cases pb
      · dsimp only [ex] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
        exact hlin (a pj) c bp.1 bp.2.1 hpa (by push_cast at hc; linarith)
      · dsimp only [ex] at hc; simp only [↓reduceIte] at hc
        exact hlin (a pj) (-c) bp.1 bp.2.1 hpa (by push_cast at hc; linarith)
    obtain ⟨w, S, hwpm, hScase, h1, h2⟩ := pairFree_sixty_classify
      (fun p hp q hq => by dsimp only; rw [hus60 p hp, hus60 q hq]; exact hpfI p hp q hq)
      hsz68 ((sum_congr rfl fun p hp => hus60 p hp).trans hsumI)
      hτm hτi hτf (fun p hp => by dsimp [s60]; rw [hτr p hp, mul_neg]) hno15
      (fun ⟨hc, T, hTs, hT3, hT0⟩ => htc ⟨hc, T, hTs, hT3,
        (sum_congr rfl fun p hp => (hus60 p (hTs hp)).symm).trans hT0⟩)
    exact (support_pent_orbits hn ha0 ha1 ha2 ha3 hbd1 hbd3 hd02 hd13
      (fun j => ⟨(habd j).1, (habd j).2.1⟩) hwpm hsz6 hScase
      (fun p hp => by obtain ⟨s, hs, hr⟩ := h1 p hp; rw [hus60 p hp] at hr; exact ⟨s, hs, hr⟩)
      (fun s hs => by
        obtain ⟨p, hp, hr⟩ := h2 s hs; rw [hus60 p hp] at hr; exact ⟨p, hp, hr⟩)).imp
      id Or.inl

private lemma square_support_iff {n : ℕ} (hn : 1 ≤ n) (d : Fin 4 → ℕ) :
    IsSquareSupportTuple n d ↔
      IsOrthogonalTuple n d ∨ IsTrigonalTuple n d ∨ IsPentInDiskTuple n d ∨
        IsPentExtTuple n d ∨ IsHeptExtTuple n d := by
  refine ⟨fun ⟨hbd, hceq, hcpos⟩ => ?_, fun h => ?_⟩
  · have h4n_cast : (4 : ℝ) * (n : ℝ) = ((4 * n : ℕ) : ℝ) := by push_cast; ring1
    have hd02 : d 0 + d 2 < 4 * n := (cos_add_pos_iff (m := 4 * n) (by omega)
      (hbd 0).2.1.le (hbd 2).2.1.le).mp (by rwa [← h4n_cast])
    have hd13 : d 1 + d 3 < 4 * n := (cos_add_pos_iff (m := 4 * n) (by omega)
      (hbd 1).2.1.le (hbd 3).2.1.le).mp (by rw [← h4n_cast]; linarith)
    by_cases horth : IsOrthogonalTuple n d
    · exact Or.inl horth
    · right
      let a : Fin 4 → ℕ := fun j => if j.1 % 2 = 0 then d j else 4 * n - d j
      have ha0 : a 0 = d 0 := rfl
      have ha1 : a 1 = 4 * n - d 1 := rfl
      have ha2 : a 2 = d 2 := rfl
      have ha3 : a 3 = 4 * n - d 3 := rfl
      have habd : ∀ j : Fin 4, 1 ≤ a j ∧ a j < 4 * n ∧ a j % 2 = d 0 % 2 := fun j => by
        have p0 := (hbd 0).2.2
        fin_cases j
        · exact ⟨(hbd 0).1, (hbd 0).2.1, rfl⟩
        · have ⟨h1a, h1b, h1c⟩ := hbd 1
          refine ⟨show 1 ≤ 4 * n - d 1 by omega, show 4 * n - d 1 < 4 * n by omega, ?_⟩
          change (4 * n - d 1) % 2 = d 0 % 2; omega
        · exact hbd 2
        · have ⟨h3a, h3b, h3c⟩ := hbd 3
          refine ⟨show 1 ≤ 4 * n - d 3 by omega, show 4 * n - d 3 < 4 * n by omega, ?_⟩
          change (4 * n - d 3) % 2 = d 0 % 2; omega
      have hapf : ∀ j k : Fin 4, j ≠ k → a j + a k ≠ 4 * n := fun j k hjk hsum => by
        have hinj : ∀ x y : Fin 4,
            cos (rp * (d x : ℝ) / (4 * (n : ℝ))) = cos (rp * (d y : ℝ) / (4 * (n : ℝ))) →
            d x = d y := fun x y h =>
          cos_pi_div_inj (m := 4 * n) (by omega) (hbd x).2.1.le (hbd y).2.1.le
            (by rwa [← h4n_cast])
        apply horth
        refine ⟨(hbd 0).1, (hbd 2).1, (hbd 2).2.2.symm, hd02, ?_⟩
        have b0 := hbd 0; have b1 := hbd 1; have b2 := hbd 2; have b3 := hbd 3
        fin_cases j <;> fin_cases k <;> dsimp [a] at hsum <;>
          simp_all only [ne_eq, not_true_eq_false]
        · left; have e : d 0 = d 1 := by omega
          exact ⟨e, hinj 2 3 (by rw [e] at hceq; linarith)⟩
        · omega
        · right; have e : d 0 = d 3 := by omega
          exact ⟨e, hinj 2 1 (by rw [e] at hceq; linarith)⟩
        · left; have e : d 0 = d 1 := by omega
          exact ⟨e, hinj 2 3 (by rw [e] at hceq; linarith)⟩
        · right; have e : d 2 = d 1 := by omega
          exact ⟨hinj 0 3 (by rw [e] at hceq; linarith), e⟩
        · omega
        · omega
        · right; have e : d 2 = d 1 := by omega
          exact ⟨hinj 0 3 (by rw [e] at hceq; linarith), e⟩
        · left; have e : d 2 = d 3 := by omega
          exact ⟨hinj 0 1 (by rw [e] at hceq; linarith), e⟩
        · right; have e : d 0 = d 3 := by omega
          exact ⟨e, hinj 2 1 (by rw [e] at hceq; linarith)⟩
        · omega
        · left; have e : d 2 = d 3 := by omega
          exact ⟨hinj 0 1 (by rw [e] at hceq; linarith), e⟩
      let ex : Fin 4 × Bool → ℤ := fun p => if p.2 then -(a p.1 : ℤ) else (a p.1 : ℤ)
      let u : Fin 4 × Bool → ℂ := fun p => root (8 * n) (ex p)
      let τ : Fin 4 × Bool → Fin 4 × Bool := fun p => (p.1, !p.2)
      let I : Finset (Fin 4 × Bool) := univ.filter (fun p => a p.1 ≠ 2 * n)
      have hpfI : PairFree u I := fun p hp q hq hpq => by
        have ⟨_, hpa⟩ := mem_filter.mp hp; have ⟨_, hqa⟩ := mem_filter.mp hq
        have hdvd := (root_add_zero_iff (by omega : 0 < 4 * n) (ex p) (ex q)).mp
          (by simpa [u, show 2 * (4 * n) = 8 * n by ring1] using hpq)
        obtain ⟨m, hm⟩ := hdvd
        have bp := habd p.1; have bq := habd q.1
        rcases p with ⟨jp, sp⟩; rcases q with ⟨jq, sq⟩
        dsimp only at bp bq hpa hqa
        have bpz : (1 : ℤ) ≤ a jp ∧ (a jp : ℤ) < 4 * n := by omega
        have bqz : (1 : ℤ) ≤ a jq ∧ (a jq : ℤ) < 4 * n := by omega
        have hmb : m = -1 ∨ m = 0 := by
          have hl : 8 * (n : ℤ) * (-2) < 8 * (n : ℤ) * m := by
            cases sp <;> cases sq <;> dsimp [ex] at hm <;> linarith
          have hu : 8 * (n : ℤ) * m < 8 * (n : ℤ) * 1 := by
            cases sp <;> cases sq <;> dsimp [ex] at hm <;> linarith
          have h1 := lt_of_mul_lt_mul_left hl (by omega : (0 : ℤ) ≤ 8 * n)
          have h2 := lt_of_mul_lt_mul_left hu (by omega : (0 : ℤ) ≤ 8 * n)
          omega
        cases sp <;> cases sq <;> dsimp [ex] at hm
        · rcases hmb with rfl | rfl <;> omega
        · have h4 : a jp + a jq = 4 * n := by rcases hmb with rfl | rfl <;> omega
          by_cases hjq : jp = jq
          · subst hjq; exact hpa (by omega)
          · exact hapf jp jq hjq h4
        · have h4 : a jp + a jq = 4 * n := by rcases hmb with rfl | rfl <;> omega
          by_cases hjq : jp = jq
          · subst hjq; exact hpa (by omega)
          · exact hapf jp jq hjq h4
        · rcases hmb with rfl | rfl <;> omega
      have hsumI : ∑ p ∈ I, u p = 0 := by
        have hpair : ∀ j : Fin 4, u (j, false) + u (j, true) =
            ((2 * cos (rp * (a j : ℝ) / (4 * (n : ℝ))) : ℝ) : ℂ) := fun j => by
          simpa [u, ex, show 2 * (4 * n) = 8 * n by ring1, Nat.cast_mul] using
            root_two_mul_add_neg (m := 4 * n) (by omega) (a j : ℤ)
        have hpair2n : ∀ j : Fin 4, a j = 2 * n → u (j, false) + u (j, true) = 0 :=
          fun j hj => by
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [hpair j, hj, show rp * ((2 * n : ℕ) : ℝ) / (4 * (n : ℝ)) = rp / 2 by
              push_cast; field_simp; ring1,
              Real.cos_pi_div_two, mul_zero, Complex.ofReal_zero]
        have hall : ∑ p : Fin 4 × Bool, u p = 0 := by
          rw [Fintype.sum_prod_type]
          simp only [Fintype.sum_bool, add_comm (u (_, true)), hpair, Fin.sum_univ_four]
          have c1 := cos_pi_sub_div (m := 4 * n) (by omega) (hbd 1).2.1.le
          have c3 := cos_pi_sub_div (m := 4 * n) (by omega) (hbd 3).2.1.le
          rw [← h4n_cast] at c1 c3
          have hc4 : cos (rp * (a 0 : ℝ) / (4 * (n : ℝ))) +
              cos (rp * (a 1 : ℝ) / (4 * (n : ℝ))) +
              cos (rp * (a 2 : ℝ) / (4 * (n : ℝ))) +
              cos (rp * (a 3 : ℝ) / (4 * (n : ℝ))) = 0 := by
            rw [ha0, ha1, ha2, ha3, c1, c3]; linarith
          exact_mod_cast (show 2 * cos (rp * (a 0 : ℝ) / (4 * (n : ℝ))) +
            2 * cos (rp * (a 1 : ℝ) / (4 * (n : ℝ))) +
            2 * cos (rp * (a 2 : ℝ) / (4 * (n : ℝ))) +
            2 * cos (rp * (a 3 : ℝ) / (4 * (n : ℝ))) = 0 by linarith)
        rw [← hall]
        have hcomp : ∑ p ∈ univ.filter (fun p : Fin 4 × Bool => a p.1 = 2 * n), u p = 0 := by
          have : ∀ j : Fin 4, (if a j = 2 * n then u (j, false) else 0) +
              (if a j = 2 * n then u (j, true) else 0) = 0 := fun j => by
            split_ifs with hj
            · exact hpair2n j hj
            · simp
          rw [sum_filter, Fintype.sum_prod_type]
          exact sum_eq_zero fun j _ => by rw [Fintype.sum_bool, add_comm]; exact this j
        have := sum_filter_add_sum_filter_not (univ : Finset (Fin 4 × Bool))
          (fun p => a p.1 = 2 * n) u
        rw [hcomp, zero_add] at this; exact this
      have hszI : (I.card = 6 ∧ ∃ j₀ : Fin 4, a j₀ = 2 * n) ∨
          (I.card = 8 ∧ ∀ j : Fin 4, a j ≠ 2 * n) := by
        by_cases hex2 : ∃ j₀ : Fin 4, a j₀ = 2 * n
        · left; refine ⟨?_, hex2⟩
          obtain ⟨j₀, hj₀⟩ := hex2
          have heqI : I = (univ.erase (j₀, false)).erase (j₀, true) := by
            ext ⟨j, b⟩
            simp only [I, mem_filter, mem_univ, mem_erase, ne_eq, Prod.mk.injEq]
            refine ⟨fun ⟨_, h⟩ => ⟨fun e => h (e.1 ▸ hj₀), fun e => h (e.1 ▸ hj₀), trivial⟩,
              fun ⟨h1, h2, _⟩ => ⟨trivial, fun h => ?_⟩⟩
            have hje : j = j₀ := by by_contra hne; exact hapf j j₀ hne (by omega)
            cases b
            · exact h2 ⟨hje, rfl⟩
            · exact h1 ⟨hje, rfl⟩
          rw [heqI, card_erase_of_mem (by simp), card_erase_of_mem (by simp)]; simp
        · right; push Not at hex2
          exact ⟨by rw [show I = univ from filter_true_of_mem fun p _ => hex2 p.1]; simp, hex2⟩
      have hsz68 : I.card = 6 ∨ I.card = 8 :=
        hszI.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      by_cases htc : HasThreeCycle u I
      · left
        have hj₀ : ∃ j₀ : Fin 4, a j₀ = 2 * n := by
          rcases hszI with ⟨_, hj⟩ | ⟨h8, _⟩
          · exact hj
          · exact absurd htc.1 (by omega)
        have heven : ∀ j : Fin 4, a j % 2 = 0 := fun j => by
          obtain ⟨j₀, hj⟩ := hj₀
          have := (habd j₀).2.2; have := (habd j).2.2; omega
        obtain ⟨q, t, rfl, hte, ht2, htle, hset⟩ := threeCycle_set_extract hn
          (fun j => ⟨(habd j).1, (habd j).2.1, heven j⟩) hj₀ hapf htc
        refine ⟨q, t, rfl, hte, ht2, htle, ?_⟩
        have horb := four_set_to_orbits (N := 12 * q) (d := d) (a := a)
          (y₀ := t) (y₁ := 6 * q) (y₂ := 8 * q - t) (y₃ := 8 * q + t)
          ha0 (by omega) ha2 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by
            rcases hset with hs | hs
            · exact Or.inl hs
            · right; rw [hs, show 12 * q - (8 * q + t) = 4 * q - t by omega,
                show 12 * q - (8 * q - t) = 4 * q + t by omega,
                show 12 * q - 6 * q = 6 * q by omega])
        rw [show 12 * q - (8 * q - t) = 4 * q + t by omega,
          show 12 * q - (8 * q + t) = 4 * q - t by omega,
          show 12 * q - 6 * q = 6 * q by omega] at horb
        rcases horb with h1 | h2 | h3
        · exact Or.inl (dihedralOrbit_trans h1
            ⟨(true, 0), funext fun j => by fin_cases j <;> rfl⟩)
        · exact Or.inr (Or.inl (dihedralOrbit_trans h2
            ⟨(false, 1), funext fun j => by fin_cases j <;> rfl⟩))
        · exact Or.inr (Or.inr (dihedralOrbit_trans h3
            ⟨(false, 1), funext fun j => by fin_cases j <;> rfl⟩))
      · right
        exact square_support_five_seven hn ha0 ha1 ha2 ha3 (hbd 1).2.1 (hbd 3).2.1
          hd02 hd13 habd hpfI hsumI hsz68
          (fun h6 => hszI.elim (fun h => h.2)
            fun h => absurd (h6.symm.trans h.1) (by norm_num)) htc
  · rcases h with ⟨h0, h2, hp, hlt, heq⟩ | htr | hpi | hpe | hhe
    · refine ⟨fun j => by fin_cases j <;> dsimp <;> omega,
        by rcases heq with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> [rw [e1, e2]; (rw [e1, e2]; ring1)], ?_⟩
      have hp' := (cos_add_pos_iff (m := 4 * n) (by omega) (by omega) (by omega)).mpr hlt
      simpa [Nat.cast_mul] using hp'
    · exact trigonal_tuple_isSupport htr
    · exact sporadic_tuple_isSupport hn (Or.inl hpi)
    · exact sporadic_tuple_isSupport hn (Or.inr (Or.inl hpe))
    · exact sporadic_tuple_isSupport hn (Or.inr (Or.inr hhe))

/-- **Theorem 1 (Complete Equal-Parity Four-Cosine Classification).** For every `n ≥ 1` and
`d : Fin 4 → ℕ`, `d` is a square support tuple of order `n` if and only if `d` belongs to one of
the five pairwise disjoint classes: orthogonal `2⁴` tuples, trigonal `3 + 3 + 2` tuples (`3 ∣ n`),
in-disk or exterior pentagonal-trigonal sporadic tuples (`15 ∣ n`, `4 + 5 = 9` chiral `D₄`-orbits),
and exterior heptagonal-trigonal sporadic tuples (`21 ∣ n`, `3` chiral `D₄`-orbits); moreover, the
in-disk square support tuples consist precisely of the in-disk orthogonal tuples, the single
in-disk trigonal branch with `q ≤ t ≤ 2q - 2` (`n = 3q`), and the four in-disk pentagonal-trigonal
orbits (`15 ∣ n`). -/
theorem four_cosine_vanishing_classification (n : ℕ) (hn : 1 ≤ n) (d : Fin 4 → ℕ) :
    (IsSquareSupportTuple n d ↔
      IsOrthogonalTuple n d ∨ IsTrigonalTuple n d ∨ IsPentInDiskTuple n d ∨
        IsPentExtTuple n d ∨ IsHeptExtTuple n d) ∧
    (¬ (IsOrthogonalTuple n d ∧ IsTrigonalTuple n d) ∧
      ¬ (IsOrthogonalTuple n d ∧ IsPentInDiskTuple n d) ∧
      ¬ (IsOrthogonalTuple n d ∧ IsPentExtTuple n d) ∧
      ¬ (IsOrthogonalTuple n d ∧ IsHeptExtTuple n d) ∧
      ¬ (IsTrigonalTuple n d ∧ IsPentInDiskTuple n d) ∧
      ¬ (IsTrigonalTuple n d ∧ IsPentExtTuple n d) ∧
      ¬ (IsTrigonalTuple n d ∧ IsHeptExtTuple n d) ∧
      ¬ (IsPentInDiskTuple n d ∧ IsPentExtTuple n d) ∧
      ¬ (IsPentInDiskTuple n d ∧ IsHeptExtTuple n d) ∧
      ¬ (IsPentExtTuple n d ∧ IsHeptExtTuple n d)) ∧
    ((IsSquareSupportTuple n d ∧ InSquareDisk n d) ↔
      (IsOrthogonalTuple n d ∧ InSquareDisk n d) ∨
      (∃ q t : ℕ, n = 3 * q ∧ t % 2 = 0 ∧ 2 ≤ t ∧ q ≤ t ∧ t + 2 ≤ 2 * q ∧
        d ∈ dihedralOrbit (quad (4 * q + t) t (6 * q) (8 * q + t))) ∨
      IsPentInDiskTuple n d) := by
  have hiff := square_support_iff hn d
  have hdisk := families_inDisk_iff hn d
  refine ⟨hiff, five_families_disjoint hn d, ?_⟩
  rw [hiff]
  refine ⟨fun ⟨hs, hd⟩ => ?_, fun h => ?_⟩
  · rcases hs with ho | htr | hpi | hpe | hhe
    · exact Or.inl ⟨ho, hd⟩
    · exact Or.inr (Or.inl ((hdisk.1 htr).mp hd))
    · exact Or.inr (Or.inr hpi)
    · exact absurd hd (hdisk.2.2.1 hpe)
    · exact absurd hd (hdisk.2.2.2 hhe)
  · rcases h with ⟨ho, hd⟩ | ⟨q, t, hnq, hte, ht2, hqt, htle, horb⟩ | hpi
    · exact ⟨Or.inl ho, hd⟩
    · have htr : IsTrigonalTuple n d := ⟨q, t, hnq, hte, ht2, htle, Or.inr (Or.inr horb)⟩
      exact ⟨Or.inr (Or.inl htr), (hdisk.1 htr).mpr ⟨q, t, hnq, hte, ht2, hqt, htle, horb⟩⟩
    · exact ⟨Or.inr (Or.inr (Or.inl hpi)), hdisk.2.1 hpi⟩

private lemma card_even_sum_lt (M : ℕ) :
    ((range M ×ˢ range M).filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      p.1 % 2 = 0 ∧ p.2 % 2 = 0 ∧ p.1 + p.2 < M)).card =
      ((M - 1) / 2) * ((M - 1) / 2 - 1) / 2 := by
  set K := (M - 1) / 2
  have hbij : ((range M ×ˢ range M).filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      p.1 % 2 = 0 ∧ p.2 % 2 = 0 ∧ p.1 + p.2 < M)).card =
      ((range K ×ˢ range K).filter (fun p => p.1 + p.2 + 1 < K)).card := by
    refine card_bij (fun p _ => (p.1 / 2 - 1, p.2 / 2 - 1))
      (fun p hp => by simp only [mem_filter, mem_product, mem_range] at hp ⊢; omega)
      (fun p₁ h₁ p₂ h₂ heq => by
        simp only [mem_filter, Prod.mk.injEq] at h₁ h₂ heq; ext <;> omega)
      fun q hq => ⟨(2 * (q.1 + 1), 2 * (q.2 + 1)),
        by simp only [mem_filter, mem_product, mem_range] at hq ⊢; omega,
        by ext <;> dsimp <;> omega⟩
  rw [hbij]; clear hbij
  induction K with
  | zero => simp
  | succ m ih =>
    rcases m with _ | r
    · simp
    · have hsplit : ((range (r + 2) ×ˢ range (r + 2)).filter (fun p => p.1 + p.2 + 1 < r + 2)) =
          ((range (r + 1) ×ˢ range (r + 1)).filter (fun p => p.1 + p.2 + 1 < r + 1)) ∪
          (range (r + 1)).image (fun i => (i, r - i)) := by
        ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_range, mem_union, mem_image,
          Prod.mk.injEq]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · by_cases hlt : a + b + 1 < r + 1
          · exact Or.inl ⟨⟨by omega, by omega⟩, hlt⟩
          · exact Or.inr ⟨a, by omega, rfl, by omega⟩
        · rcases h with h | ⟨i, hi, rfl, rfl⟩ <;> omega
      have hdis : Disjoint
          ((range (r + 1) ×ˢ range (r + 1)).filter (fun p => p.1 + p.2 + 1 < r + 1))
          ((range (r + 1)).image (fun i => (i, r - i))) :=
        disjoint_right.mpr fun p hp hl => by
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
          simp only [mem_filter] at hl; have := mem_range.mp hi; omega
      rw [hsplit, card_union_of_disjoint hdis, ih,
        card_image_of_injective _ (fun x y h => congr_arg Prod.fst h), card_range]
      have hd1 : 2 ∣ (r + 1) * r := (Nat.even_mul.mpr (by
        rcases Nat.even_or_odd r with h | h
        · exact Or.inr h
        · exact Or.inl (by obtain ⟨c, rfl⟩ := h; exact ⟨c + 1, by ring1⟩))).two_dvd
      refine Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) ?_
      have hmul : (r + 2) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring1
      have hd2 : 2 ∣ (r + 1 + 1) * (r + 1) := hmul ▸ dvd_add hd1 ⟨r + 1, rfl⟩
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_add, Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]; ring1

private lemma card_odd_sum_lt (M : ℕ) :
    ((range M ×ˢ range M).filter (fun p => p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 + p.2 < M)).card =
      ((M + 1) / 2) * ((M + 1) / 2 - 1) / 2 := by
  set K := (M + 1) / 2
  have hbij : ((range M ×ˢ range M).filter (fun p =>
      p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 + p.2 < M)).card =
      ((range (2 * K + 1) ×ˢ range (2 * K + 1)).filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
        p.1 % 2 = 0 ∧ p.2 % 2 = 0 ∧ p.1 + p.2 < 2 * K + 1)).card := by
    refine card_bij (fun p _ => (p.1 + 1, p.2 + 1))
      (fun p hp => by simp only [mem_filter, mem_product, mem_range] at hp ⊢; omega)
      (fun p₁ _ p₂ _ heq => by simp only [Prod.mk.injEq] at heq; ext <;> omega)
      fun q hq => ⟨(q.1 - 1, q.2 - 1),
        by simp only [mem_filter, mem_product, mem_range] at hq ⊢; omega,
        by simp only [mem_filter] at hq; ext <;> dsimp <;> omega⟩
  rw [hbij, card_even_sum_lt (2 * K + 1), show (2 * K + 1 - 1) / 2 = K by omega]

private lemma orthogonal_ncard {n : ℕ} (hn : 1 ≤ n) :
    {d : Fin 4 → ℕ | IsOrthogonalTuple n d ∧ d 0 = d 2 ∧ InSquareDisk n d}.ncard = n ∧
    {d : Fin 4 → ℕ | IsOrthogonalTuple n d ∧ d 0 ≠ d 2 ∧ InSquareDisk n d}.ncard =
      2 * n * (n - 1) ∧
    {d : Fin 4 → ℕ | IsOrthogonalTuple n d ∧ InSquareDisk n d}.ncard = n * (2 * n - 1) ∧
    {d : Fin 4 → ℕ | IsOrthogonalTuple n d}.ncard = (2 * n - 1) * (4 * n - 3) := by
  let P_all := ((range (4 * n) ×ˢ range (4 * n)).filter
    (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 % 2 = p.2 % 2 ∧ p.1 + p.2 < 4 * n))
  have hP_all : P_all.card = (2 * n - 1) ^ 2 := by
    have hsplit : P_all =
        ((range (4 * n) ×ˢ range (4 * n)).filter
          (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 % 2 = 0 ∧ p.2 % 2 = 0 ∧ p.1 + p.2 < 4 * n)) ∪
        ((range (4 * n) ×ˢ range (4 * n)).filter
          (fun p => p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 + p.2 < 4 * n)) := by
      ext ⟨a, b⟩; simp only [P_all, mem_filter, mem_product, mem_range, mem_union]; omega
    have hdis : Disjoint
        ((range (4 * n) ×ˢ range (4 * n)).filter
          (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 % 2 = 0 ∧ p.2 % 2 = 0 ∧ p.1 + p.2 < 4 * n))
        ((range (4 * n) ×ˢ range (4 * n)).filter
          (fun p => p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 + p.2 < 4 * n)) :=
      disjoint_left.mpr fun p h1 h2 => by simp only [mem_filter] at h1 h2; omega
    rw [hsplit, card_union_of_disjoint hdis, card_even_sum_lt (4 * n), card_odd_sum_lt (4 * n),
      show (4 * n - 1) / 2 = 2 * n - 1 by omega, show (4 * n + 1) / 2 = 2 * n by omega]
    have h1 : (2 * n - 1) * (2 * n - 1 - 1) / 2 = (2 * n - 1) * (n - 1) := by
      have he : (2 * n - 1) * (2 * n - 1 - 1) = 2 * ((2 * n - 1) * (n - 1)) := by
        rcases n with _ | m; · omega
        rw [show 2 * (m + 1) - 1 - 1 = 2 * m by omega, show m + 1 - 1 = m by omega]; ring1
      rw [he, Nat.mul_div_cancel_left _ (by norm_num)]
    have h2 : 2 * n * (2 * n - 1) / 2 = n * (2 * n - 1) := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [h1, h2]
    rcases n with _ | m; · omega
    simp only [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show m + 1 - 1 = m by omega]; ring1
  let P_in := ((range (4 * n) ×ˢ range (4 * n)).filter
    (fun p => n ≤ p.1 ∧ n ≤ p.2 ∧ p.1 % 2 = p.2 % 2 ∧ p.1 + p.2 < 4 * n))
  have hP_in : P_in.card = n ^ 2 := by
    have hbij : P_in.card = ((range (2 * n + 2) ×ˢ range (2 * n + 2)).filter
        (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 % 2 = p.2 % 2 ∧ p.1 + p.2 < 2 * n + 2)).card := by
      refine card_bij (fun p _ => (p.1 - n + 1, p.2 - n + 1))
        (fun p hp => by simp only [P_in, mem_filter, mem_product, mem_range] at hp ⊢; omega)
        (fun p₁ h₁ p₂ h₂ heq => by
          simp only [P_in, mem_filter, Prod.mk.injEq] at h₁ h₂ heq; ext <;> omega)
        fun q hq => ⟨(q.1 + n - 1, q.2 + n - 1),
          by simp only [P_in, mem_filter, mem_product, mem_range] at hq ⊢; omega,
          by simp only [mem_filter] at hq; ext <;> dsimp <;> omega⟩
    rw [hbij]
    have hsplit : ((range (2 * n + 2) ×ˢ range (2 * n + 2)).filter
        (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 % 2 = p.2 % 2 ∧ p.1 + p.2 < 2 * n + 2)) =
        ((range (2 * n + 2) ×ˢ range (2 * n + 2)).filter
          (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 % 2 = 0 ∧ p.2 % 2 = 0 ∧ p.1 + p.2 < 2 * n + 2)) ∪
        ((range (2 * n + 2) ×ˢ range (2 * n + 2)).filter
          (fun p => p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 + p.2 < 2 * n + 2)) := by
      ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_range, mem_union]; omega
    have hdis : Disjoint
        ((range (2 * n + 2) ×ˢ range (2 * n + 2)).filter
          (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 % 2 = 0 ∧ p.2 % 2 = 0 ∧ p.1 + p.2 < 2 * n + 2))
        ((range (2 * n + 2) ×ˢ range (2 * n + 2)).filter
          (fun p => p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 + p.2 < 2 * n + 2)) :=
      disjoint_left.mpr fun p h1 h2 => by simp only [mem_filter] at h1 h2; omega
    rw [hsplit, card_union_of_disjoint hdis, card_even_sum_lt, card_odd_sum_lt,
      show (2 * n + 2 - 1) / 2 = n by omega, show (2 * n + 2 + 1) / 2 = n + 1 by omega,
      Nat.add_sub_cancel]
    have hd1 : 2 ∣ n * (n - 1) := (Nat.even_mul.mpr (by
      rcases Nat.even_or_odd n with h | h
      · exact Or.inl h
      · right; obtain ⟨c, rfl⟩ := h; exact ⟨c, by omega⟩)).two_dvd
    have hd2 : 2 ∣ (n + 1) * n := (Nat.even_mul.mpr (by
      rcases Nat.even_or_odd n with h | h
      · exact Or.inr h
      · left; obtain ⟨c, rfl⟩ := h; exact ⟨c + 1, by ring1⟩)).two_dvd
    refine Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) ?_
    rw [Nat.mul_add, Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
    rcases n with _ | m; · omega
    simp only [Nat.add_sub_cancel]; ring1
  have horth_disk : ∀ d : Fin 4 → ℕ, IsOrthogonalTuple n d →
      (InSquareDisk n d ↔ n ≤ d 0 ∧ n ≤ d 2) := fun d ⟨_, _, _, hlt, heq⟩ => by
    refine ⟨fun hd => ?_, fun ⟨h0, h2⟩ j => ?_⟩
    · have j0 := (hd 0).1; have j1 := (hd 1).1; have j2 := (hd 2).1; have j3 := (hd 3).1
      simp only [Fin.isValue, Fin.reduceAdd] at j0 j1 j2 j3
      rcases heq with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
    · rcases heq with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> (fin_cases j <;> simp <;> omega)
  have h1 : {d : Fin 4 → ℕ | IsOrthogonalTuple n d ∧ d 0 = d 2 ∧ InSquareDisk n d} =
      (((Ico n (2 * n)).image (fun a => quad a a a a)) : Set (Fin 4 → ℕ)) := by
    ext d; simp only [Set.mem_ofPred, coe_image, Set.mem_image, mem_coe, mem_Ico]
    refine ⟨fun ⟨ho, he, hd⟩ => ?_, ?_⟩
    · have ⟨h0, _⟩ := (horth_disk d ho).mp hd
      refine ⟨d 0, ⟨h0, by have := ho.2.2.2.1; omega⟩, funext fun j => ?_⟩
      have := ho.2.2.2.2; fin_cases j <;> simp [quad] <;> omega
    · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
      have ho : IsOrthogonalTuple n (quad a a a a) := by simp [IsOrthogonalTuple, quad]; omega
      exact ⟨ho, rfl, (horth_disk _ ho).mpr ⟨ha1, ha1⟩⟩
  have hc1 : {d : Fin 4 → ℕ | IsOrthogonalTuple n d ∧ d 0 = d 2 ∧ InSquareDisk n d}.ncard = n := by
    rw [h1, Set.ncard_coe_finset, card_image_of_injective _ (fun x y h => congr_fun h 0),
      Nat.card_Ico]; omega
  let mkO : Bool × (ℕ × ℕ) → (Fin 4 → ℕ) := fun bp =>
    if bp.1 then quad bp.2.1 bp.2.2 bp.2.2 bp.2.1 else quad bp.2.1 bp.2.1 bp.2.2 bp.2.2
  have hmkO_inj : ∀ S : Finset (ℕ × ℕ), (∀ p ∈ S, p.1 ≠ p.2) →
      Set.InjOn mkO (((univ : Finset Bool) ×ˢ S : Finset _) : Set _) := by
    rintro S hne ⟨b1, p1⟩ h1 ⟨b2, p2⟩ h2 heq
    have hp1 : p1.1 ≠ p1.2 := hne p1 (mem_product.mp h1).2
    have e0 := congr_fun heq 0; have e1 := congr_fun heq 1; have e2 := congr_fun heq 2
    cases b1 <;> cases b2 <;> simp only [mkO, quad, ↓reduceIte, Bool.false_eq_true] at e0 e1 e2
    · exact Prod.ext rfl (Prod.ext e0 e2)
    · exact absurd (e1.trans e2.symm) hp1
    · exact absurd (e0.trans e1.symm) hp1
    · exact Prod.ext rfl (Prod.ext e0 e2)
  have h2 : {d : Fin 4 → ℕ | IsOrthogonalTuple n d ∧ d 0 ≠ d 2 ∧ InSquareDisk n d} =
      ((((univ : Finset Bool) ×ˢ (P_in.filter (fun p => p.1 ≠ p.2))).image mkO) :
        Set (Fin 4 → ℕ)) := by
    ext d; simp only [Set.mem_ofPred, coe_image, Set.mem_image, mem_coe, mem_product,
      mem_univ, true_and, mem_filter, P_in, mem_range]
    refine ⟨fun ⟨ho, hne, hd⟩ => ?_, ?_⟩
    · have ⟨h0, h2⟩ := (horth_disk d ho).mp hd
      have hlt := ho.2.2.2.1
      have hd0 : d 0 < 4 * n := by have := ho.1; have := ho.2.1; omega
      have hd2 : d 2 < 4 * n := by have := ho.1; have := ho.2.1; omega
      rcases ho.2.2.2.2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨(false, (d 0, d 2)), ⟨⟨⟨hd0, hd2⟩, h0, h2, ho.2.2.1, hlt⟩, hne⟩,
          funext fun j => by fin_cases j <;> simp [mkO, quad, e1, e2]⟩
      · exact ⟨(true, (d 0, d 2)), ⟨⟨⟨hd0, hd2⟩, h0, h2, ho.2.2.1, hlt⟩, hne⟩,
          funext fun j => by fin_cases j <;> simp [mkO, quad, e1, e2]⟩
    · rintro ⟨⟨b, ⟨x, y⟩⟩, ⟨⟨_, hx, hy, hp, hlt⟩, hne⟩, rfl⟩
      cases b
      · have ho : IsOrthogonalTuple n (mkO (false, (x, y))) :=
          ⟨le_trans hn hx, le_trans hn hy, hp, hlt, Or.inl ⟨rfl, rfl⟩⟩
        exact ⟨ho, hne, (horth_disk _ ho).mpr ⟨hx, hy⟩⟩
      · have ho : IsOrthogonalTuple n (mkO (true, (x, y))) :=
          ⟨le_trans hn hx, le_trans hn hy, hp, hlt, Or.inr ⟨rfl, rfl⟩⟩
        exact ⟨ho, hne, (horth_disk _ ho).mpr ⟨hx, hy⟩⟩
  have hPin_diag : (P_in.filter (fun p => p.1 = p.2)).card = n := by
    have : P_in.filter (fun p => p.1 = p.2) = (Ico n (2 * n)).image (fun a => (a, a)) := by
      ext ⟨x, y⟩; simp only [P_in, mem_filter, mem_product, mem_range, mem_image, mem_Ico,
        Prod.mk.injEq]
      exact ⟨fun h => ⟨x, ⟨by omega, by omega⟩, rfl, by omega⟩,
        by rintro ⟨a, ha, rfl, rfl⟩; omega⟩
    rw [this, card_image_of_injective _ (fun x y h => congr_arg Prod.fst h), Nat.card_Ico]; omega
  have hc2 : {d : Fin 4 → ℕ | IsOrthogonalTuple n d ∧ d 0 ≠ d 2 ∧ InSquareDisk n d}.ncard =
      2 * n * (n - 1) := by
    rw [h2, Set.ncard_coe_finset, card_image_of_injOn
      (hmkO_inj _ fun p hp => (mem_filter.mp hp).2), card_product]
    have hsum := card_filter_add_card_filter_not (s := P_in) (fun p => p.1 = p.2)
    rw [hPin_diag, hP_in] at hsum
    have hdiff : (P_in.filter (fun p => p.1 ≠ p.2)).card = n * (n - 1) := by
      rcases n with _ | m; · omega
      simp only [Nat.add_sub_cancel]; zify at hsum ⊢; linarith
    simp only [card_univ, Fintype.card_bool, hdiff]; ring1
  have hc3 : {d : Fin 4 → ℕ | IsOrthogonalTuple n d ∧ InSquareDisk n d}.ncard =
      n * (2 * n - 1) := by
    have hu : {d : Fin 4 → ℕ | IsOrthogonalTuple n d ∧ InSquareDisk n d} =
        {d | IsOrthogonalTuple n d ∧ d 0 = d 2 ∧ InSquareDisk n d} ∪
        {d | IsOrthogonalTuple n d ∧ d 0 ≠ d 2 ∧ InSquareDisk n d} := by
      ext d; simp only [Set.mem_ofPred, Set.mem_union]; tauto
    rw [hu, Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h1' h2' => h2'.2.1 h1'.2.1)
      (by rw [h1]; exact Set.toFinite _) (by rw [h2]; exact Set.toFinite _), hc1, hc2]
    rcases n with _ | m; · omega
    simp only [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show m + 1 - 1 = m by omega]; ring1
  have h4 : {d : Fin 4 → ℕ | IsOrthogonalTuple n d} =
      (((Ico 1 (2 * n)).image (fun a => quad a a a a)) : Set (Fin 4 → ℕ)) ∪
      ((((univ : Finset Bool) ×ˢ (P_all.filter (fun p => p.1 ≠ p.2))).image mkO) :
        Set (Fin 4 → ℕ)) := by
    ext d; simp only [Set.mem_ofPred, Set.mem_union, coe_image, Set.mem_image, mem_coe,
      mem_Ico, mem_product, mem_univ, true_and, mem_filter, P_all, mem_range]
    refine ⟨fun ⟨h0, h2', hp, hlt, heq⟩ => ?_, fun h => ?_⟩
    · by_cases he : d 0 = d 2
      · exact Or.inl ⟨d 0, ⟨h0, by omega⟩, funext fun j => by
          fin_cases j <;> simp [quad] <;> omega⟩
      · right
        have hd0 : d 0 < 4 * n := by omega
        have hd2 : d 2 < 4 * n := by omega
        rcases heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact ⟨(false, (d 0, d 2)), ⟨⟨⟨hd0, hd2⟩, h0, h2', hp, hlt⟩, he⟩,
            funext fun j => by fin_cases j <;> simp [mkO, quad, e1, e2]⟩
        · exact ⟨(true, (d 0, d 2)), ⟨⟨⟨hd0, hd2⟩, h0, h2', hp, hlt⟩, he⟩,
            funext fun j => by fin_cases j <;> simp [mkO, quad, e1, e2]⟩
    · rcases h with ⟨a, ha, rfl⟩ | ⟨⟨b, ⟨x, y⟩⟩, ⟨⟨_, hx, hy, hp, hlt⟩, _⟩, rfl⟩
      · exact ⟨ha.1, ha.1, rfl, show a + a < 4 * n by have := ha.2; omega, Or.inl ⟨rfl, rfl⟩⟩
      · cases b <;> exact ⟨hx, hy, hp, hlt, by simp [mkO, quad]⟩
  have hPall_diag : (P_all.filter (fun p => p.1 = p.2)).card = 2 * n - 1 := by
    have : P_all.filter (fun p => p.1 = p.2) = (Ico 1 (2 * n)).image (fun a => (a, a)) := by
      ext ⟨x, y⟩; simp only [P_all, mem_filter, mem_product, mem_range, mem_image, mem_Ico,
        Prod.mk.injEq]
      exact ⟨fun h => ⟨x, ⟨by omega, by omega⟩, rfl, by omega⟩,
        by rintro ⟨a, ha, rfl, rfl⟩; omega⟩
    rw [this, card_image_of_injective _ (fun x y h => congr_arg Prod.fst h), Nat.card_Ico]
  have hc4 : {d : Fin 4 → ℕ | IsOrthogonalTuple n d}.ncard = (2 * n - 1) * (4 * n - 3) := by
    have hdis : Disjoint
        (((Ico 1 (2 * n)).image (fun a => quad a a a a)) : Set (Fin 4 → ℕ))
        ((((univ : Finset Bool) ×ˢ (P_all.filter (fun p => p.1 ≠ p.2))).image mkO) :
          Set (Fin 4 → ℕ)) := Set.disjoint_left.mpr fun d hd1 hd2 => by
      obtain ⟨a, _, rfl⟩ := (mem_image.mp hd1)
      obtain ⟨⟨b, ⟨x, y⟩⟩, hp, heq⟩ := (mem_image.mp hd2)
      have hne : x ≠ y := (mem_filter.mp (mem_product.mp hp).2).2
      have e0 := congr_fun heq 0; have e2 := congr_fun heq 2
      cases b <;> simp [mkO, quad] at e0 e2 <;> omega
    rw [h4, Set.ncard_union_eq hdis (Set.toFinite _) (Set.toFinite _),
      Set.ncard_coe_finset, Set.ncard_coe_finset,
      card_image_of_injective _ (fun x y h => congr_fun h 0), Nat.card_Ico,
      card_image_of_injOn (hmkO_inj _ fun p hp => (mem_filter.mp hp).2), card_product,
      card_univ, Fintype.card_bool]
    have hsum := card_filter_add_card_filter_not (s := P_all) (fun p => p.1 = p.2)
    rw [hPall_diag, hP_all] at hsum
    zify [show 1 ≤ 2 * n by omega, show 3 ≤ 4 * n by omega] at hsum ⊢; linarith
  exact ⟨hc1, hc2, hc3, hc4⟩

private lemma quad_inj {a b c e : ℕ}
    (h : a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e) :
    ∀ i j : Fin 4, quad a b c e i = quad a b c e j → i = j := fun i j hij => by
  have h01 := h.1; have h02 := h.2.1; have h03 := h.2.2.1
  have h12 := h.2.2.2.1; have h13 := h.2.2.2.2.1; have h23 := h.2.2.2.2.2
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij h01
  · exact absurd hij h02
  · exact absurd hij h03
  · exact absurd hij.symm h01
  · rfl
  · exact absurd hij h12
  · exact absurd hij h13
  · exact absurd hij.symm h02
  · exact absurd hij.symm h12
  · rfl
  · exact absurd hij h23
  · exact absurd hij.symm h03
  · exact absurd hij.symm h13
  · exact absurd hij.symm h23
  · rfl

private lemma finite_dihedral_ncard {α : Type*} (S : Finset α)
    (G : α → Fin 4 → ℕ)
    (hinj : ∀ x ∈ S, ∀ i j : Fin 4, G x i = G x j → i = j)
    (hdis : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G x ∉ dihedralOrbit (G y)) :
    {d : Fin 4 → ℕ | ∃ x ∈ S, d ∈ dihedralOrbit (G x)}.ncard = 8 * S.card := by
  classical
  have hfin : ∀ x : α, (dihedralOrbit (G x)).Finite := fun x => Set.finite_range _
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : {d : Fin 4 → ℕ | ∃ x ∈ insert a s, d ∈ dihedralOrbit (G x)} =
        dihedralOrbit (G a) ∪ {d | ∃ x ∈ s, d ∈ dihedralOrbit (G x)} := by
      ext d; simp [or_and_right, exists_or]
    have hd : Disjoint (dihedralOrbit (G a)) {d | ∃ x ∈ s, d ∈ dihedralOrbit (G x)} :=
      Set.disjoint_right.mpr fun d ⟨x, hx, hdx⟩ hda =>
        hdis a (mem_insert_self a s) x (mem_insert_of_mem hx)
          (fun h => ha (h ▸ hx)) (dihedralOrbit_trans (dihedralOrbit_symm hda) hdx)
    have hsfin : {d | ∃ x ∈ s, d ∈ dihedralOrbit (G x)}.Finite :=
      (s.finite_toSet.biUnion fun x _ => hfin x).subset fun d ⟨x, hx, hd⟩ =>
        Set.mem_iUnion₂.mpr ⟨x, mem_coe.mpr hx, hd⟩
    rw [heq, Set.ncard_union_eq hd (hfin a) hsfin,
      dihedralOrbit_card_eight (hinj a (mem_insert_self a s)),
      ih (fun x hx => hinj x (mem_insert_of_mem hx))
        (fun x hx y hy => hdis x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)),
      card_insert_of_notMem ha]
    ring1

private lemma trigonal_sporadic_ncard {n : ℕ} (hn : 1 ≤ n) :
    {d : Fin 4 → ℕ | IsTrigonalTuple n d}.ncard =
      (if n % 3 = 0 then 8 * (n - 3) else 0) ∧
    {d : Fin 4 → ℕ | IsTrigonalTuple n d ∧ InSquareDisk n d}.ncard =
      (if n % 3 = 0 then if n % 2 = 1 then 4 * (n - 3) / 3 else 4 * n / 3 else 0) ∧
    {d : Fin 4 → ℕ | IsPentInDiskTuple n d}.ncard = (if n % 15 = 0 then 32 else 0) ∧
    {d : Fin 4 → ℕ | IsPentExtTuple n d}.ncard = (if n % 15 = 0 then 40 else 0) ∧
    {d : Fin 4 → ℕ | IsHeptExtTuple n d}.ncard = (if n % 21 = 0 then 24 else 0) := by
  have horb_mem : ∀ {g₁ g₂ : Fin 4 → ℕ}, g₁ ∈ dihedralOrbit g₂ →
      ∀ j : Fin 4, g₁ j = g₂ 0 ∨ g₁ j = g₂ 1 ∨ g₁ j = g₂ 2 ∨ g₁ j = g₂ 3 :=
    fun ⟨s, hs⟩ j => by
      rw [← hs]; dsimp [dihedralAct]
      generalize (if s.1 then s.2 - j else s.2 + j) = r
      fin_cases r <;> simp
  have htr : {d : Fin 4 → ℕ | IsTrigonalTuple n d}.ncard =
      (if n % 3 = 0 then 8 * (n - 3) else 0) := by
    by_cases h3 : n % 3 = 0
    · rw [if_pos h3]
      set q := n / 3
      have hnq : n = 3 * q := by omega
      let G : Fin 3 × ℕ → Fin 4 → ℕ := fun p => match p.1.1 with
        | 0 => quad (2 * p.2) (4 * q - 2 * p.2) (6 * q) (4 * q + 2 * p.2)
        | 1 => quad (4 * q - 2 * p.2) (2 * p.2) (6 * q) (8 * q - 2 * p.2)
        | _ => quad (4 * q + 2 * p.2) (2 * p.2) (6 * q) (8 * q + 2 * p.2)
      let S : Finset (Fin 3 × ℕ) := univ ×ˢ Ico 1 q
      have heq : {d : Fin 4 → ℕ | IsTrigonalTuple n d} =
          {d | ∃ x ∈ S, d ∈ dihedralOrbit (G x)} := by
        ext d; simp only [Set.mem_ofPred, IsTrigonalTuple, S, mem_product, mem_univ,
          true_and, mem_Ico]
        refine ⟨?_, ?_⟩
        · rintro ⟨q', t, hnq', hte, ht2, htle, h1 | h2 | h3⟩
          all_goals
            have hqq : q' = q := by omega
            subst hqq
            have htr' : 2 * (t / 2) = t := by omega
          · exact ⟨(0, t / 2), ⟨by omega, by omega⟩, by simpa [G, htr'] using h1⟩
          · exact ⟨(1, t / 2), ⟨by omega, by omega⟩, by simpa [G, htr'] using h2⟩
          · exact ⟨(2, t / 2), ⟨by omega, by omega⟩, by simpa [G, htr'] using h3⟩
        · rintro ⟨⟨c, r⟩, ⟨hr1, hr2⟩, hd⟩
          refine ⟨q, 2 * r, hnq, by omega, by omega, by omega, ?_⟩
          fin_cases c
          · exact Or.inl hd
          · exact Or.inr (Or.inl hd)
          · exact Or.inr (Or.inr hd)
      rw [heq, finite_dihedral_ncard S G
        (fun ⟨c, r⟩ hp => by
          have ⟨_, _⟩ := mem_Ico.mp (mem_product.mp hp).2
          fin_cases c <;> exact quad_inj (by omega))
        (fun ⟨c1, r1⟩ h1 ⟨c2, r2⟩ h2 hne horb => by
          have ⟨_, _⟩ := mem_Ico.mp (mem_product.mp h1).2
          have ⟨_, _⟩ := mem_Ico.mp (mem_product.mp h2).2
          have hne' : c1 ≠ c2 ∨ r1 ≠ r2 := by
            by_contra hb; push Not at hb; exact hne (Prod.ext hb.1 hb.2)
          let mx : Fin 3 → ℕ → ℕ := fun c r =>
            if c.1 = 0 then 6 * q else if c.1 = 1 then 8 * q - 2 * r else 8 * q + 2 * r
          have hmax : ∀ (c : Fin 3) (r : ℕ), 1 ≤ r → r < q → ∀ j : Fin 4,
              G (c, r) j ≤ mx c r := fun c r _ _ j => by
            fin_cases c <;> fin_cases j <;>
              (dsimp [G, mx]; simp only [quad_0, quad_1, quad_2, quad_3]; omega)
          have hge : ∀ (a1 : Fin 3) (s1 : ℕ) (a2 : Fin 3) (s2 : ℕ), 1 ≤ s2 → s2 < q →
              G (a1, s1) ∈ dihedralOrbit (G (a2, s2)) → G (a1, s1) 3 ≤ mx a2 s2 :=
            fun a1 s1 a2 s2 ha2 hb2 ⟨g, hg⟩ => by rw [← hg]; exact hmax a2 s2 ha2 hb2 _
          have u1 := hge c1 r1 c2 r2 (by omega) (by omega) horb
          have u2 := hge c2 r2 c1 r1 (by omega) (by omega) (dihedralOrbit_symm horb)
          have m0 := horb_mem horb 0
          fin_cases c1 <;> fin_cases c2 <;>
            (dsimp [G, mx] at u1 u2 m0;
             simp only [quad_0, quad_1, quad_2, quad_3] at u1 u2 m0;
             rcases hne' with hc | hr
             · (first | exact absurd rfl hc | omega)
             · omega)),
        card_product, card_univ, Fintype.card_fin, Nat.card_Ico]
      omega
    · rw [if_neg h3]; convert Set.ncard_empty (Fin 4 → ℕ)
      ext d; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      rintro ⟨q, _, hnq, _⟩; omega
  have htr_in : {d : Fin 4 → ℕ | IsTrigonalTuple n d ∧ InSquareDisk n d}.ncard =
      (if n % 3 = 0 then if n % 2 = 1 then 4 * (n - 3) / 3 else 4 * n / 3 else 0) := by
    by_cases h3 : n % 3 = 0
    · rw [if_pos h3]
      set q := n / 3
      have hnq : n = 3 * q := by omega
      let G : ℕ → Fin 4 → ℕ := fun r => quad (4 * q + 2 * r) (2 * r) (6 * q) (8 * q + 2 * r)
      let S : Finset ℕ := Ico (max 1 ((q + 1) / 2)) q
      have heq : {d : Fin 4 → ℕ | IsTrigonalTuple n d ∧ InSquareDisk n d} =
          {d | ∃ r ∈ S, d ∈ dihedralOrbit (G r)} := by
        ext d; simp only [Set.mem_ofPred, S, mem_Ico]
        refine ⟨fun ⟨ht, hd⟩ => ?_, fun ⟨r, ⟨hr1, hr2⟩, hd⟩ => ?_⟩
        · obtain ⟨q', t, hnq', hte, ht2, hqt, htle, horb⟩ :=
            ((families_inDisk_iff hn d).1 ht).mp hd
          have : q' = q := by omega
          subst this
          have htr' : 2 * (t / 2) = t := by omega
          exact ⟨t / 2, ⟨by omega, by omega⟩, by simpa [G, htr'] using horb⟩
        · have ht : IsTrigonalTuple n d :=
            ⟨q, 2 * r, hnq, by omega, by omega, by omega, Or.inr (Or.inr hd)⟩
          exact ⟨ht, ((families_inDisk_iff hn d).1 ht).mpr
            ⟨q, 2 * r, hnq, by omega, by omega, by omega, by omega, hd⟩⟩
      rw [heq, finite_dihedral_ncard S G
        (fun r hr => by have ⟨_, _⟩ := mem_Ico.mp hr; exact quad_inj (by omega))
        (fun r1 h1 r2 h2 hne horb => by
          have ⟨_, _⟩ := mem_Ico.mp h1; have ⟨_, _⟩ := mem_Ico.mp h2
          have m1 : 2 * r1 = 4 * q + 2 * r2 ∨ 2 * r1 = 2 * r2 ∨
            2 * r1 = 6 * q ∨ 2 * r1 = 8 * q + 2 * r2 := horb_mem horb 1
          omega),
        Nat.card_Ico]
      split_ifs <;> omega
    · rw [if_neg h3]; convert Set.ncard_empty (Fin 4 → ℕ)
      ext d; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨q, _, hnq, _⟩, _⟩; omega
  have hspor_card : ∀ (M m : ℕ) (G : Fin m → Fin 4 → ℕ), 0 < M →
      (∀ a : Fin m, ∀ i j : Fin 4, G a i = G a j → i = j) →
      (∀ a b : Fin m, a ≠ b → ∀ k : ℕ, 0 < k →
        (fun j => k * G a j) ∉ dihedralOrbit (fun j => k * G b j)) →
      {d : Fin 4 → ℕ | M ∣ n ∧ ∃ a : Fin m, d ∈ dihedralOrbit (fun j => n / M * G a j)}.ncard =
        (if n % M = 0 then 8 * m else 0) := by
    intro M m G hM hinj hdis
    by_cases hMn : n % M = 0
    · rw [if_pos hMn]
      have hdvd : M ∣ n := Nat.dvd_of_mod_eq_zero hMn
      have hk : 0 < n / M := Nat.div_pos (Nat.le_of_dvd hn hdvd) hM
      have heq : {d : Fin 4 → ℕ | M ∣ n ∧ ∃ a : Fin m,
          d ∈ dihedralOrbit (fun j => n / M * G a j)} =
          {d | ∃ a ∈ (univ : Finset (Fin m)), d ∈ dihedralOrbit (fun j => n / M * G a j)} := by
        ext d; simp [hdvd]
      rw [heq, finite_dihedral_ncard univ (fun a j => n / M * G a j)
        (fun a _ i j hij => hinj a i j (Nat.eq_of_mul_eq_mul_left hk hij))
        (fun a _ b _ hab => hdis a b hab (n / M) hk), card_univ, Fintype.card_fin]
    · rw [if_neg hMn]; convert Set.ncard_empty (Fin 4 → ℕ)
      ext d; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hd, _⟩; exact hMn (Nat.mod_eq_zero_of_dvd hd)
  refine ⟨htr, htr_in, ?_, ?_, ?_⟩
  · let G : Fin 4 → Fin 4 → ℕ := fun a => match a.1 with
      | 0 => quad 12 20 30 24 | 1 => quad 12 20 36 30
      | 2 => quad 12 24 40 30 | _ => quad 8 24 40 28
    have heq : {d | IsPentInDiskTuple n d} =
        {d | 15 ∣ n ∧ ∃ a : Fin 4, d ∈ dihedralOrbit (fun j => n / 15 * G a j)} := by
      ext d; simp only [Set.mem_ofPred, IsPentInDiskTuple, sporadicPentInDisk,
        List.mem_cons, List.not_mem_nil, or_false, Fin.exists_fin_succ, Fin.exists_fin_zero,
        or_false]
      exact and_congr_right fun _ => by simp only [exists_eq_or_imp, exists_eq_left]; rfl
    rw [heq, hspor_card 15 4 G (by norm_num)
      (fun a => by fin_cases a <;> exact quad_inj (by norm_num))
      (fun a b hab k hk ho => by
        have hm : ∀ j : Fin 4, G a j = G b 0 ∨ G a j = G b 1 ∨ G a j = G b 2 ∨ G a j = G b 3 :=
          fun j => by
            rcases horb_mem ho j with h | h | h | h
            · exact Or.inl (Nat.eq_of_mul_eq_mul_left hk h)
            · exact Or.inr (Or.inl (Nat.eq_of_mul_eq_mul_left hk h))
            · exact Or.inr (Or.inr (Or.inl (Nat.eq_of_mul_eq_mul_left hk h)))
            · exact Or.inr (Or.inr (Or.inr (Nat.eq_of_mul_eq_mul_left hk h)))
        have hn0 : ∀ x : Fin 4,
            ¬ (G a x = G b 0 ∨ G a x = G b 1 ∨ G a x = G b 2 ∨ G a x = G b 3) → False :=
          fun x hx => hx (hm x)
        fin_cases a <;> fin_cases b <;>
          first
          | exact absurd rfl hab
          | exact hn0 0 (by simp only [G, quad_0, quad_1, quad_2, quad_3]; omega)
          | exact hn0 1 (by simp only [G, quad_0, quad_1, quad_2, quad_3]; omega)
          | exact hn0 2 (by simp only [G, quad_0, quad_1, quad_2, quad_3]; omega)
          | exact hn0 3 (by simp only [G, quad_0, quad_1, quad_2, quad_3]; omega))]
  · let G : Fin 5 → Fin 4 → ℕ := fun a => match a.1 with
      | 0 => quad 4 12 20 16 | 1 => quad 4 12 44 40 | 2 => quad 4 16 48 40
      | 3 => quad 8 20 32 24 | _ => quad 8 20 36 28
    have heq : {d | IsPentExtTuple n d} =
        {d | 15 ∣ n ∧ ∃ a : Fin 5, d ∈ dihedralOrbit (fun j => n / 15 * G a j)} := by
      ext d; simp only [Set.mem_ofPred, IsPentExtTuple, sporadicPentExt,
        List.mem_cons, List.not_mem_nil, or_false, Fin.exists_fin_succ, Fin.exists_fin_zero,
        or_false]
      exact and_congr_right fun _ => by simp only [exists_eq_or_imp, exists_eq_left]; rfl
    rw [heq, hspor_card 15 5 G (by norm_num)
      (fun a => by fin_cases a <;> exact quad_inj (by norm_num))
      (fun a b hab k hk ho => by
        have hm : ∀ j : Fin 4, G a j = G b 0 ∨ G a j = G b 1 ∨ G a j = G b 2 ∨ G a j = G b 3 :=
          fun j => by
            rcases horb_mem ho j with h | h | h | h
            · exact Or.inl (Nat.eq_of_mul_eq_mul_left hk h)
            · exact Or.inr (Or.inl (Nat.eq_of_mul_eq_mul_left hk h))
            · exact Or.inr (Or.inr (Or.inl (Nat.eq_of_mul_eq_mul_left hk h)))
            · exact Or.inr (Or.inr (Or.inr (Nat.eq_of_mul_eq_mul_left hk h)))
        have hn0 : ∀ x : Fin 4,
            ¬ (G a x = G b 0 ∨ G a x = G b 1 ∨ G a x = G b 2 ∨ G a x = G b 3) → False :=
          fun x hx => hx (hm x)
        fin_cases a <;> fin_cases b <;>
          first
          | exact absurd rfl hab
          | exact hn0 0 (by simp only [G, quad_0, quad_1, quad_2, quad_3]; omega)
          | exact hn0 1 (by simp only [G, quad_0, quad_1, quad_2, quad_3]; omega)
          | exact hn0 2 (by simp only [G, quad_0, quad_1, quad_2, quad_3]; omega))]
  · let G : Fin 3 → Fin 4 → ℕ := fun a => match a.1 with
      | 0 => quad 12 24 36 28 | 1 => quad 12 24 56 48 | _ => quad 12 28 60 48
    have heq : {d | IsHeptExtTuple n d} =
        {d | 21 ∣ n ∧ ∃ a : Fin 3, d ∈ dihedralOrbit (fun j => n / 21 * G a j)} := by
      ext d; simp only [Set.mem_ofPred, IsHeptExtTuple, sporadicHeptExt,
        List.mem_cons, List.not_mem_nil, or_false, Fin.exists_fin_succ, Fin.exists_fin_zero,
        or_false]
      exact and_congr_right fun _ => by simp only [exists_eq_or_imp, exists_eq_left]; rfl
    rw [heq, hspor_card 21 3 G (by norm_num)
      (fun a => by fin_cases a <;> exact quad_inj (by norm_num))
      (fun a b hab k hk ho => by
        have hm : ∀ j : Fin 4, G a j = G b 0 ∨ G a j = G b 1 ∨ G a j = G b 2 ∨ G a j = G b 3 :=
          fun j => by
            rcases horb_mem ho j with h | h | h | h
            · exact Or.inl (Nat.eq_of_mul_eq_mul_left hk h)
            · exact Or.inr (Or.inl (Nat.eq_of_mul_eq_mul_left hk h))
            · exact Or.inr (Or.inr (Or.inl (Nat.eq_of_mul_eq_mul_left hk h)))
            · exact Or.inr (Or.inr (Or.inr (Nat.eq_of_mul_eq_mul_left hk h)))
        have hn0 : ∀ x : Fin 4,
            ¬ (G a x = G b 0 ∨ G a x = G b 1 ∨ G a x = G b 2 ∨ G a x = G b 3) → False :=
          fun x hx => hx (hm x)
        fin_cases a <;> fin_cases b <;>
          first
          | exact absurd rfl hab
          | exact hn0 1 (by simp only [G, quad_0, quad_1, quad_2, quad_3]; omega)
          | exact hn0 2 (by simp only [G, quad_0, quad_1, quad_2, quad_3]; omega))]

private def IsRectSupportTuple (k ε : ℕ) (d : Fin 4 → ℕ) : Prop :=
  (∀ j : Fin 4, 1 ≤ d j ∧ d j < 2 * k) ∧
  d 0 % 2 = ε % 2 ∧ d 2 % 2 = ε % 2 ∧
  d 1 % 2 = (ε + k) % 2 ∧ d 3 % 2 = (ε + k) % 2 ∧
  d 0 + d 2 < 2 * k ∧ d 1 + d 3 < 2 * k

private def InRectDisk (k : ℕ) (d : Fin 4 → ℕ) : Prop :=
  ∀ j : Fin 4, k ≤ d j + d (j + 1) ∧ d j + d (j + 1) ≤ 3 * k ∧
    d j ≤ d (j + 1) + k ∧ d (j + 1) ≤ d j + k

private lemma rect_support_ncard {k : ℕ} (hk : 1 ≤ k) :
    2 * ({d | IsRectSupportTuple k 0 d}.ncard + {d | IsRectSupportTuple k 1 d}.ncard) =
      (if k % 2 = 0 then (k - 1) ^ 2 * (k ^ 2 - 2 * k + 2)
       else k * (k - 1) ^ 2 * (k - 2)) ∧
    12 * ({d | IsRectSupportTuple k 0 d ∧ InRectDisk k d}.ncard +
      {d | IsRectSupportTuple k 1 d ∧ InRectDisk k d}.ncard) =
      k ^ 2 * (k ^ 2 - 1) := by
  let Ppar : ℕ → Finset (ℕ × ℕ) := fun p =>
    (range (2 * k) ×ˢ range (2 * k)).filter
      (fun x => 1 ≤ x.1 ∧ 1 ≤ x.2 ∧ x.1 % 2 = p % 2 ∧ x.2 % 2 = p % 2 ∧ x.1 + x.2 < 2 * k)
  have hP0 : 2 * (Ppar 0).card = (k - 1) * (k - 2) := by
    have heq : Ppar 0 = (range (2 * k) ×ˢ range (2 * k)).filter
        (fun x => 1 ≤ x.1 ∧ 1 ≤ x.2 ∧ x.1 % 2 = 0 ∧ x.2 % 2 = 0 ∧ x.1 + x.2 < 2 * k) := rfl
    rw [heq, card_even_sum_lt (2 * k), show (2 * k - 1) / 2 = k - 1 by omega]
    exact Nat.mul_div_cancel' (Nat.even_mul.mpr (by
      rcases Nat.even_or_odd (k - 1) with h | h
      · exact Or.inl h
      · right; obtain ⟨c, hc⟩ := h; exact ⟨c, by omega⟩)).two_dvd
  have hP1 : 2 * (Ppar 1).card = k * (k - 1) := by
    have heq : Ppar 1 = (range (2 * k) ×ˢ range (2 * k)).filter
        (fun x => x.1 % 2 = 1 ∧ x.2 % 2 = 1 ∧ x.1 + x.2 < 2 * k) := by
      clear hP0; ext ⟨a, b⟩; simp only [Ppar, mem_filter, mem_product, mem_range]; omega
    rw [heq, card_odd_sum_lt (2 * k), show (2 * k + 1) / 2 = k by omega]
    exact Nat.mul_div_cancel' (Nat.even_mul.mpr (by
      rcases Nat.even_or_odd k with h | h
      · exact Or.inl h
      · right; obtain ⟨c, rfl⟩ := h; exact ⟨c, by omega⟩)).two_dvd
  have hext_ε : ∀ ε : ℕ, {d | IsRectSupportTuple k ε d}.ncard =
      (Ppar ε).card * (Ppar (ε + k)).card := fun ε => by
    let mkR : (ℕ × ℕ) × (ℕ × ℕ) → Fin 4 → ℕ := fun pq => quad pq.1.1 pq.2.1 pq.1.2 pq.2.2
    have heq : {d | IsRectSupportTuple k ε d} =
        (((Ppar ε ×ˢ Ppar (ε + k)).image mkR) : Set (Fin 4 → ℕ)) := by
      ext d; simp only [Set.mem_ofPred, IsRectSupportTuple, coe_image, Set.mem_image,
        mem_coe, mem_product, Ppar, mem_filter, mem_range]
      refine ⟨fun ⟨hb, p0, p2, p1, p3, s0, s1⟩ =>
        ⟨((d 0, d 2), (d 1, d 3)), ⟨⟨⟨(hb 0).2, (hb 2).2⟩, (hb 0).1, (hb 2).1, p0, p2, s0⟩,
          ⟨⟨(hb 1).2, (hb 3).2⟩, (hb 1).1, (hb 3).1, p1, p3, s1⟩⟩,
          funext fun j => by fin_cases j <;> simp [mkR, quad]⟩, ?_⟩
      rintro ⟨⟨⟨a, c⟩, ⟨b, e⟩⟩, ⟨⟨⟨ha, hc⟩, ha1, hc1, pa, pc, sac⟩,
        ⟨⟨hb, he⟩, hb1, he1, pb, pe, sbe⟩⟩, rfl⟩
      exact ⟨fun j => by fin_cases j <;> simp [mkR, quad, *], pa, pc, pb, pe, sac, sbe⟩
    rw [heq, Set.ncard_coe_finset, card_image_of_injective _ (fun x y h =>
      Prod.ext (Prod.ext (congr_fun h 0) (congr_fun h 2))
        (Prod.ext (congr_fun h 1) (congr_fun h 3))), card_product]
  have hPcongr : ∀ a b : ℕ, a % 2 = b % 2 → Ppar a = Ppar b := fun a b hab => by
    simp only [Ppar, hab]
  have hext : 2 * ({d | IsRectSupportTuple k 0 d}.ncard +
      {d | IsRectSupportTuple k 1 d}.ncard) =
      (if k % 2 = 0 then (k - 1) ^ 2 * (k ^ 2 - 2 * k + 2)
       else k * (k - 1) ^ 2 * (k - 2)) := by
    rw [hext_ε 0, hext_ε 1]
    split_ifs with hke
    · rw [hPcongr (0 + k) 0 (by simpa using hke),
        hPcongr (1 + k) 1 (by clear hP0 hP1; omega)]
      refine Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) ?_
      have h4 : 2 * (2 * ((Ppar 0).card * (Ppar 0).card + (Ppar 1).card * (Ppar 1).card)) =
          (2 * (Ppar 0).card) ^ 2 + (2 * (Ppar 1).card) ^ 2 := by ring1
      rw [h4, hP0, hP1]
      have hk2 : 2 ≤ k := by clear hP0 hP1; omega
      zify [hk, hk2, show 2 * k ≤ k ^ 2 by
        calc 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
          _ = k ^ 2 := (sq k).symm]
      ring1
    · rw [hPcongr (0 + k) 1 (by clear hP0 hP1; omega),
        hPcongr (1 + k) 0 (by clear hP0 hP1; omega)]
      rcases eq_or_ne k 1 with rfl | hne1
      · norm_num at hP0; simp [hP0]
      · have hk2 : 2 ≤ k := by clear hP0 hP1; omega
        refine Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) ?_
        have h4 : 2 * (2 * ((Ppar 0).card * (Ppar 1).card + (Ppar 1).card * (Ppar 0).card)) =
            2 * ((2 * (Ppar 0).card) * (2 * (Ppar 1).card)) := by ring1
        rw [h4, hP0, hP1]; zify [hk, hk2]; ring1
  have hin : 12 * ({d | IsRectSupportTuple k 0 d ∧ InRectDisk k d}.ncard +
      {d | IsRectSupportTuple k 1 d ∧ InRectDisk k d}.ncard) = k ^ 2 * (k ^ 2 - 1) := by
    clear hP0 hP1 hext_ε hPcongr hext
    let U : Set (Fin 4 → ℕ) :=
      {d | (IsRectSupportTuple k 0 d ∨ IsRectSupportTuple k 1 d) ∧ InRectDisk k d}
    let B : Finset (Fin 4 → ℕ) := (Ico 1 k).biUnion fun r =>
      ((((range (2 * k) ×ˢ range (2 * k)).filter
          (fun p => p.1 % 2 = r % 2 ∧ p.2 % 2 = r % 2 ∧ p.1 + p.2 < 2 * k ∧
            min p.1 p.2 = r)) ×ˢ
        ((range (r + 1) ×ˢ range (r + 1)).filter (fun q => q.1 + q.2 < r))).image
        fun pq => quad pq.1.1 (k - r + 2 * pq.2.1) pq.1.2 (k - r + 2 * pq.2.2))
    have hUB : U = (B : Set (Fin 4 → ℕ)) := by
      ext d; simp only [U, B, Set.mem_ofPred, coe_biUnion, coe_image, Set.mem_iUnion,
        Set.mem_image, mem_coe, mem_Ico, mem_product, mem_filter, mem_range]
      refine ⟨fun ⟨hr, hd⟩ => ?_, ?_⟩
      · set r := min (d 0) (d 2)
        have ⟨hb, hp02, hp1, hp3, hs0, hs1⟩ : (∀ j, 1 ≤ d j ∧ d j < 2 * k) ∧
            d 0 % 2 = d 2 % 2 ∧ d 1 % 2 = (r + k) % 2 ∧ d 3 % 2 = (r + k) % 2 ∧
            d 0 + d 2 < 2 * k ∧ d 1 + d 3 < 2 * k := by
          have hrp : r % 2 = d 0 % 2 := by
            have hp : d 2 % 2 = d 0 % 2 :=
              hr.elim (fun h => h.2.2.1.trans h.2.1.symm) (fun h => h.2.2.1.trans h.2.1.symm)
            rcases le_total (d 0) (d 2) with h | h
            · simp only [r, min_eq_left h]
            · simp only [r, min_eq_right h, hp]
          rcases hr with ⟨b, p0, p2, p1, p3, s0, s1⟩ | ⟨b, p0, p2, p1, p3, s0, s1⟩ <;>
            exact ⟨b, by omega, by omega, by omega, s0, s1⟩
        have hrk : 1 ≤ r ∧ r < k := by have := hb 0; have := hb 2; omega
        have hj0 := hd 0; have hj1 := hd 1; have hj2 := hd 2; have hj3 := hd 3
        simp only [Fin.isValue, Fin.reduceAdd] at hj0 hj1 hj2 hj3
        have hd1b : k - r ≤ d 1 ∧ d 1 ≤ k + r := by omega
        have hd3b : k - r ≤ d 3 ∧ d 3 ≤ k + r := by omega
        clear hj0 hj1 hj2 hj3
        have hr02 : r ≤ d 0 ∧ r ≤ d 2 ∧ (r = d 0 ∨ r = d 2) :=
          ⟨min_le_left _ _, min_le_right _ _, min_choice _ _⟩
        have hp0r : d 0 % 2 = r % 2 := by rcases hr02.2.2 with e | e <;> omega
        have hp2r : d 2 % 2 = r % 2 := by omega
        set q1 := (d 1 - (k - r)) / 2
        set q3 := (d 3 - (k - r)) / 2
        have hq1e : d 1 = k - r + 2 * q1 := by omega
        have hq3e : d 3 = k - r + 2 * q3 := by omega
        refine ⟨r, hrk, ((d 0, d 2), (q1, q3)),
          ⟨⟨⟨(hb 0).2, (hb 2).2⟩, hp0r, hp2r, hs0, rfl⟩,
           ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩⟩,
          funext fun j => by fin_cases j <;> simp [quad, hq1e, hq3e]⟩
      · rintro ⟨r, ⟨hr1, hr2⟩, ⟨⟨a, c⟩, ⟨q1, q3⟩⟩,
          ⟨⟨⟨ha, hc⟩, pa, pc, sac, hmin⟩, ⟨⟨hq1, hq3⟩, sq⟩⟩, rfl⟩
        have har : r ≤ a := by rw [← hmin]; exact min_le_left a c
        have hcr : r ≤ c := by rw [← hmin]; exact min_le_right a c
        clear hmin
        dsimp only at ha hc pa pc sac hq1 hq3 sq har hcr
        have hb1 : 1 ≤ k - r + 2 * q1 ∧ k - r + 2 * q1 < 2 * k := by omega
        have hb3 : 1 ≤ k - r + 2 * q3 ∧ k - r + 2 * q3 < 2 * k := by omega
        have hq' : ∀ j : Fin 4, 1 ≤ quad a (k - r + 2 * q1) c (k - r + 2 * q3) j ∧
            quad a (k - r + 2 * q1) c (k - r + 2 * q3) j < 2 * k := fun j => by
          fin_cases j
          · exact ⟨le_trans hr1 har, ha⟩
          · exact hb1
          · exact ⟨le_trans hr1 hcr, hc⟩
          · exact hb3
        have hdk : InRectDisk k (quad a (k - r + 2 * q1) c (k - r + 2 * q3)) := by
          have bd : ∀ x y : ℕ, r ≤ x → x + r < 2 * k → y < r →
              k ≤ x + (k - r + 2 * y) ∧ x + (k - r + 2 * y) ≤ 3 * k ∧
              x ≤ (k - r + 2 * y) + k ∧ k - r + 2 * y ≤ x + k := fun _ _ _ _ _ => by omega
          have har' : a + r < 2 * k := by omega
          have hcr' : c + r < 2 * k := by omega
          have hq1' : q1 < r := by omega
          have hq3' : q3 < r := by omega
          intro j; fin_cases j
          · exact bd a q1 har har' hq1'
          · obtain ⟨u1, u2, u3, u4⟩ := bd c q1 hcr hcr' hq1'
            exact ⟨by rw [add_comm]; exact u1, by rw [add_comm]; exact u2, u4, u3⟩
          · exact bd c q3 hcr hcr' hq3'
          · obtain ⟨u1, u2, u3, u4⟩ := bd a q3 har har' hq3'
            exact ⟨by rw [add_comm]; exact u1, by rw [add_comm]; exact u2, u4, u3⟩
        refine ⟨?_, hdk⟩
        by_cases hre : r % 2 = 0
        · exact Or.inl ⟨hq', show a % 2 = 0 by omega, show c % 2 = 0 by omega,
            show (k - r + 2 * q1) % 2 = (0 + k) % 2 by omega,
            show (k - r + 2 * q3) % 2 = (0 + k) % 2 by omega,
            sac, show (k - r + 2 * q1) + (k - r + 2 * q3) < 2 * k by omega⟩
        · exact Or.inr ⟨hq', show a % 2 = 1 by omega, show c % 2 = 1 by omega,
            show (k - r + 2 * q1) % 2 = (1 + k) % 2 by omega,
            show (k - r + 2 * q3) % 2 = (1 + k) % 2 by omega,
            sac, show (k - r + 2 * q1) + (k - r + 2 * q3) < 2 * k by omega⟩
    have hsumU : {d | IsRectSupportTuple k 0 d ∧ InRectDisk k d}.ncard +
        {d | IsRectSupportTuple k 1 d ∧ InRectDisk k d}.ncard = B.card := by
      have hu : U = {d | IsRectSupportTuple k 0 d ∧ InRectDisk k d} ∪
          {d | IsRectSupportTuple k 1 d ∧ InRectDisk k d} := by
        ext d; simp [U, or_and_right]
      have hfin : U.Finite := by rw [hUB]; exact B.finite_toSet
      rw [← Set.ncard_union_eq (Set.disjoint_left.mpr fun d h0 h1 => by
          have := h0.1.2.1; have := h1.1.2.1; omega)
        (hfin.subset (by rw [hu]; exact Set.subset_union_left))
        (hfin.subset (by rw [hu]; exact Set.subset_union_right)), ← hu, hUB,
        Set.ncard_coe_finset]
    have hcardA : ∀ r ∈ Ico 1 k,
        ((range (2 * k) ×ˢ range (2 * k)).filter
          (fun p => p.1 % 2 = r % 2 ∧ p.2 % 2 = r % 2 ∧ p.1 + p.2 < 2 * k ∧
            min p.1 p.2 = r)).card = 2 * (k - r) - 1 := fun r hr => by
      have ⟨hr1, hr2⟩ := mem_Ico.mp hr
      set S1 : Finset (ℕ × ℕ) := (range (k - r)).image (fun s => (r, r + 2 * s))
      set S2 : Finset (ℕ × ℕ) := (Ico 1 (k - r)).image (fun s => (r + 2 * s, r))
      have heq : (range (2 * k) ×ˢ range (2 * k)).filter
          (fun p => p.1 % 2 = r % 2 ∧ p.2 % 2 = r % 2 ∧ p.1 + p.2 < 2 * k ∧
            min p.1 p.2 = r) = S1 ∪ S2 := by
        ext ⟨a, b⟩; simp only [S1, S2, mem_filter, mem_product, mem_range, mem_union,
          mem_image, mem_Ico, Prod.mk.injEq]
        refine ⟨fun ⟨_, pa, pb, sab, hm⟩ => ?_, fun h => ?_⟩
        · by_cases har : a = r
          · have : r ≤ b := by rw [← hm]; exact min_le_right a b
            exact Or.inl ⟨(b - r) / 2, by clear hm; omega, har.symm, by clear hm; omega⟩
          · have hrb : r = b ∧ r ≤ a := ⟨by rcases min_choice a b with e | e <;> omega,
              by rw [← hm]; exact min_le_left a b⟩
            exact Or.inr ⟨(a - r) / 2, ⟨by clear hm; omega, by clear hm; omega⟩,
              by clear hm; omega, hrb.1⟩
        · rcases h with ⟨s, hs, rfl, rfl⟩ | ⟨s, hs, rfl, rfl⟩ <;> omega
      have hdis : Disjoint S1 S2 := disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨s1, _, rfl⟩ := mem_image.mp h1; obtain ⟨s2, hs2, he⟩ := mem_image.mp h2
        simp only [Prod.mk.injEq] at he; have := (mem_Ico.mp hs2).1; omega
      rw [heq, card_union_of_disjoint hdis,
        card_image_of_injective _ (fun x y h => by simp only [Prod.mk.injEq] at h; omega),
        card_image_of_injective _ (fun x y h => by simp only [Prod.mk.injEq] at h; omega),
        card_range, Nat.card_Ico]; omega
    have hcardQ : ∀ r : ℕ,
        2 * ((range (r + 1) ×ˢ range (r + 1)).filter (fun q => q.1 + q.2 < r)).card =
          r * (r + 1) := fun r => by
      have hbij : ((range (r + 1) ×ˢ range (r + 1)).filter (fun q => q.1 + q.2 < r)).card =
          ((range (2 * r + 2) ×ˢ range (2 * r + 2)).filter
            (fun p => p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 + p.2 < 2 * r + 2)).card :=
        card_bij (fun q _ => (2 * q.1 + 1, 2 * q.2 + 1))
          (fun q hq => by simp only [mem_filter, mem_product, mem_range] at hq ⊢; omega)
          (fun q1 _ q2 _ h => by simp only [Prod.mk.injEq] at h; ext <;> omega)
          fun p hp => ⟨(p.1 / 2, p.2 / 2),
            by simp only [mem_filter, mem_product, mem_range] at hp ⊢; omega,
            by simp only [mem_filter] at hp; ext <;> dsimp <;> omega⟩
      rw [hbij, card_odd_sum_lt (2 * r + 2), show (2 * r + 2 + 1) / 2 = r + 1 by omega,
        Nat.add_sub_cancel, mul_comm (r + 1) r]
      exact Nat.mul_div_cancel' (Nat.even_mul.mpr (by
        rcases Nat.even_or_odd r with h | h
        · exact Or.inl h
        · right; obtain ⟨c, rfl⟩ := h; exact ⟨c + 1, by ring1⟩)).two_dvd
    have hBc : 2 * B.card = ∑ r ∈ Ico 1 k, (2 * (k - r) - 1) * (r * (r + 1)) := by
      have hpw : (Ico 1 k : Set ℕ).PairwiseDisjoint (fun r =>
          ((((range (2 * k) ×ˢ range (2 * k)).filter
              (fun p => p.1 % 2 = r % 2 ∧ p.2 % 2 = r % 2 ∧ p.1 + p.2 < 2 * k ∧
                min p.1 p.2 = r)) ×ˢ
            ((range (r + 1) ×ˢ range (r + 1)).filter (fun q => q.1 + q.2 < r))).image
            fun pq => quad pq.1.1 (k - r + 2 * pq.2.1) pq.1.2 (k - r + 2 * pq.2.2))) :=
        fun r1 _ r2 _ hne => disjoint_left.mpr fun d h1 h2 => by
          obtain ⟨pq1, hp1, rfl⟩ := mem_image.mp h1
          obtain ⟨pq2, hp2, heq⟩ := mem_image.mp h2
          have m1 := (mem_filter.mp (mem_product.mp hp1).1).2.2.2
          have m2 := (mem_filter.mp (mem_product.mp hp2).1).2.2.2
          have e0 := congr_fun heq 0; have e2 := congr_fun heq 2
          simp only [quad_0, quad_2] at e0 e2; rw [← m1.2, ← m2.2, e0, e2] at hne; exact hne rfl
      dsimp only [B]; rw [card_biUnion hpw, mul_sum]
      refine sum_congr rfl fun r hr => ?_
      have hrk := (mem_Ico.mp hr).2
      rw [card_image_of_injective _ (fun x y h => by
        have e0 := congr_fun h 0; have e1 := congr_fun h 1
        have e2 := congr_fun h 2; have e3 := congr_fun h 3
        simp only [quad_0, quad_1, quad_2, quad_3] at e0 e1 e2 e3
        clear hcardA hcardQ
        exact Prod.ext (Prod.ext e0 e2) (Prod.ext (by omega) (by omega))),
        card_product, hcardA r hr, ← mul_left_comm, hcardQ r]
    have htri : ∀ m : ℕ, 3 * ∑ r ∈ Ico 1 m, r * (r + 1) = (m - 1) * m * (m + 1) := fun m => by
      induction m with
      | zero => simp
      | succ t ih =>
        rcases t with _ | u
        · simp
        · rw [Nat.Ico_succ_right_eq_insert_Ico (by omega),
            sum_insert (by simp), Nat.mul_add, ih]
          simp only [Nat.add_sub_cancel]; ring1
    have hpoly : ∀ m : ℕ, 1 ≤ m →
        6 * ∑ r ∈ Ico 1 m, (2 * (m - r) - 1) * (r * (r + 1)) = m ^ 2 * (m ^ 2 - 1) := by
      intro m hm
      induction m with
      | zero => omega
      | succ t ih =>
        rcases t with _ | u
        · simp
        · set m := u + 1
          rw [Nat.Ico_succ_right_eq_insert_Ico (show 1 ≤ m by omega), sum_insert (by simp),
            show 2 * (m + 1 - m) - 1 = 1 by omega, one_mul]
          have hstep : ∑ r ∈ Ico 1 m, (2 * (m + 1 - r) - 1) * (r * (r + 1)) =
              (∑ r ∈ Ico 1 m, (2 * (m - r) - 1) * (r * (r + 1))) +
              2 * ∑ r ∈ Ico 1 m, r * (r + 1) := by
            rw [mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun r hr => ?_
            have hrlt := (mem_Ico.mp hr).2
            rw [show 2 * (m + 1 - r) - 1 = (2 * (m - r) - 1) + 2 by omega, add_mul]
          rw [hstep, Nat.mul_add 6 (m * (m + 1)), Nat.mul_add 6 (_ : ℕ), ih (by omega),
            show 6 * (2 * ∑ r ∈ Ico 1 m, r * (r + 1)) =
              4 * (3 * ∑ r ∈ Ico 1 m, r * (r + 1)) by ring1, htri m]
          zify [show 1 ≤ m by omega, show 1 ≤ m ^ 2 from Nat.one_le_pow 2 m (by omega),
            show 1 ≤ (m + 1) ^ 2 from Nat.one_le_pow 2 (m + 1) (by omega)]
          ring1
    rw [hsumU, show 12 * B.card = 6 * (2 * B.card) by ring1, hBc, hpoly k hk]
  exact ⟨hext, hin⟩

/-- The `k`-th vertex of the canonical unit-circumradius regular `m`-gon in `ℂ`. -/
noncomputable def regularNGonVertex (m : ℕ) (k : Fin m) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (↑(k : ℕ) : ℂ) / (↑m : ℂ))

/-- A finite set `P : Finset ℂ` is the vertex set of a square bounded by the sides and diagonals
of the canonical regular `m`-gon if `P` is the four-point image of a square of positive
circumradius `r` and every consecutive edge is contained in a chord joining two distinct vertices
of the regular `m`-gon. -/
def IsBoundedSquare (m : ℕ) (P : Finset ℂ) : Prop :=
  ∃ (c u : ℂ) (r : ℝ), 0 < r ∧ ‖u‖ = 1 ∧
    let v : ℕ → ℂ := fun k =>
      c + (↑r : ℂ) * u * Complex.exp (2 * ↑Real.pi * Complex.I * (↑k : ℂ) / 4)
    (P : Set ℂ) = v '' (Finset.range 4 : Set ℕ) ∧
    ∀ k ∈ Finset.range 4, ∃ i j : Fin m, i ≠ j ∧
      segment ℝ (v k) (v ((k + 1) % 4)) ⊆
        segment ℝ (regularNGonVertex m i) (regularNGonVertex m j)

/-- OEIS A402844 (`n ≥ 1`): the number of squares bounded by the sides and diagonals of a regular
`4n`-gon. -/
noncomputable def a402844 (n : ℕ) : ℕ :=
  Set.ncard {P : Finset ℂ | IsBoundedSquare (4 * n) P}

/-- The full affine line in `ℂ` passing through vertices `i` and `j` of the canonical regular
`m`-gon. -/
def regularNGonLine (m : ℕ) (i j : Fin m) : Set ℂ :=
  {z : ℂ | ∃ s : ℝ, z = ((1 - s : ℝ) : ℂ) * regularNGonVertex m i +
    (s : ℂ) * regularNGonVertex m j}

/-- A finite set `P : Finset ℂ` is a square formed by the full extended side and diagonal lines
of the canonical regular `m`-gon if every consecutive edge lies on a line through two distinct
vertices of the regular `m`-gon. -/
def IsExtendedSquare (m : ℕ) (P : Finset ℂ) : Prop :=
  ∃ (c u : ℂ) (r : ℝ), 0 < r ∧ ‖u‖ = 1 ∧
    let v : ℕ → ℂ := fun k =>
      c + (↑r : ℂ) * u * Complex.exp (2 * ↑Real.pi * Complex.I * (↑k : ℂ) / 4)
    (P : Set ℂ) = v '' (Finset.range 4 : Set ℕ) ∧
    ∀ k ∈ Finset.range 4, ∃ i j : Fin m, i ≠ j ∧
      segment ℝ (v k) (v ((k + 1) % 4)) ⊆ regularNGonLine m i j

/-- Number of squares formed by the full extended side and diagonal lines of a regular
`4n`-gon. -/
noncomputable def extendedSquareCount (n : ℕ) : ℕ :=
  Set.ncard {P : Finset ℂ | IsExtendedSquare (4 * n) P}

/-- A finite set `P : Finset ℂ` is a rectangle (squares included) bounded by the sides and
diagonals of the canonical regular `m`-gon if `P` is the four-point vertex set of a nondegenerate
rectangle of positive half-side lengths `a, b > 0` and every consecutive edge is contained in a
chord joining two distinct vertices of the regular `m`-gon. -/
def IsBoundedRectangle (m : ℕ) (P : Finset ℂ) : Prop :=
  ∃ (c u : ℂ) (a b : ℝ), 0 < a ∧ 0 < b ∧ ‖u‖ = 1 ∧
    let v : ℕ → ℂ := fun k =>
      c + u * ((if k = 0 ∨ k = 1 then (↑a : ℂ) else -(↑a : ℂ)) +
        (if k = 1 ∨ k = 2 then (↑b : ℂ) else -(↑b : ℂ)) * Complex.I)
    (P : Set ℂ) = v '' (Finset.range 4 : Set ℕ) ∧
    ∀ k ∈ Finset.range 4, ∃ i j : Fin m, i ≠ j ∧
      segment ℝ (v k) (v ((k + 1) % 4)) ⊆
        segment ℝ (regularNGonVertex m i) (regularNGonVertex m j)

/-- Number of rectangles (squares included) bounded by the sides and diagonals of a regular
`m`-gon. -/
noncomputable def boundedRectangleCount (m : ℕ) : ℕ :=
  Set.ncard {P : Finset ℂ | IsBoundedRectangle m P}

/-- A finite set `P : Finset ℂ` is a rectangle (squares included) formed by the full extended
side and diagonal lines of the canonical regular `m`-gon. -/
def IsExtendedRectangle (m : ℕ) (P : Finset ℂ) : Prop :=
  ∃ (c u : ℂ) (a b : ℝ), 0 < a ∧ 0 < b ∧ ‖u‖ = 1 ∧
    let v : ℕ → ℂ := fun k =>
      c + u * ((if k = 0 ∨ k = 1 then (↑a : ℂ) else -(↑a : ℂ)) +
        (if k = 1 ∨ k = 2 then (↑b : ℂ) else -(↑b : ℂ)) * Complex.I)
    (P : Set ℂ) = v '' (Finset.range 4 : Set ℕ) ∧
    ∀ k ∈ Finset.range 4, ∃ i j : Fin m, i ≠ j ∧
      segment ℝ (v k) (v ((k + 1) % 4)) ⊆ regularNGonLine m i j

/-- Number of rectangles (squares included) formed by the full extended side and diagonal lines
of a regular `m`-gon. -/
noncomputable def extendedRectangleCount (m : ℕ) : ℕ :=
  Set.ncard {P : Finset ℂ | IsExtendedRectangle m P}

/-- A bounded square `P` of the canonical regular `4n`-gon is concentric if it is centered at the
origin (equivalently, centrally symmetric under `z ↦ -z`). -/
def IsConcentricBoundedSquare (n : ℕ) (P : Finset ℂ) : Prop :=
  IsBoundedSquare (4 * n) P ∧ ∀ z ∈ P, -z ∈ P

/-- A bounded square `P` of the canonical regular `4n`-gon is achiral (with respect to the
dihedral symmetry group `D_{4n}` of the host regular `4n`-gon) if it is preserved by a reflection
`z ↦ exp(2πi k/(4n)) * conj(z)` of the regular `4n`-gon. -/
def IsAchiralBoundedSquare (n : ℕ) (P : Finset ℂ) : Prop :=
  IsBoundedSquare (4 * n) P ∧
  ∃ k : Fin (4 * n), ∀ z ∈ P, root (4 * n) (↑(k : ℕ)) * starRingEnd ℂ z ∈ P

/-- General orientation-preserving (`conjFlag = false`) or orientation-reversing
(`conjFlag = true`) Euclidean similarity `z ↦ a * z + b` or `z ↦ a * conj(z) + b` of `ℂ`. -/
def similarityMap (a b : ℂ) (conjFlag : Bool) (z : ℂ) : ℂ :=
  a * (if conjFlag then starRingEnd ℂ z else z) + b

/-- A finite set `P : Finset ℂ` is a square bounded by the sides and diagonals of the transformed
regular `m`-gon `k ↦ f (regularNGonVertex m k)`. -/
def IsBoundedSquareIn (m : ℕ) (f : ℂ → ℂ) (P : Finset ℂ) : Prop :=
  ∃ (c u : ℂ) (r : ℝ), 0 < r ∧ ‖u‖ = 1 ∧
    let v : ℕ → ℂ := fun k =>
      c + (↑r : ℂ) * u * Complex.exp (2 * ↑Real.pi * Complex.I * (↑k : ℂ) / 4)
    (P : Set ℂ) = v '' (Finset.range 4 : Set ℕ) ∧
    ∀ k ∈ Finset.range 4, ∃ i j : Fin m, i ≠ j ∧
      segment ℝ (v k) (v ((k + 1) % 4)) ⊆
        segment ℝ (f (regularNGonVertex m i)) (f (regularNGonVertex m j))

private lemma vertex_eq_root (m : ℕ) (k : Fin m) :
    regularNGonVertex m k = root m (k.val : ℤ) := by
  simp [regularNGonVertex, root]

private lemma segment_sub_line (m : ℕ) (i j : Fin m) :
    segment ℝ (regularNGonVertex m i) (regularNGonVertex m j) ⊆ regularNGonLine m i j := by
  intro z hz
  simp only [segment_eq_image, Set.mem_image, Set.mem_Icc, real_smul] at hz
  obtain ⟨s, _, rfl⟩ := hz; exact ⟨s, by push_cast; rfl⟩

private lemma chord_support_core {m : ℕ} (hm : 1 ≤ m) (t d : ℕ)
    (hd1 : 1 ≤ d) (hd2 : d < m) (hpar : d % 2 = t % 2) :
    let i : Fin m := ⟨((t + 2 * m - d) / 2) % m, mod_lt _ hm⟩
    let j : Fin m := ⟨((t + d) / 2) % m, mod_lt _ hm⟩
    i ≠ j ∧ regularNGonLine m i j = {z : ℂ | (z * cJ (root (2 * m) t)).re = cos (rp * d / m)} ∧
      segment ℝ (regularNGonVertex m i) (regularNGonVertex m j) =
        {z : ℂ | (z * cJ (root (2 * m) t)).re = cos (rp * d / m) ∧ ‖z‖ ≤ 1} := by
  intro i j
  have h2a : 2 * (((t + 2 * m - d) / 2 : ℕ) : ℤ) = (t : ℤ) + 2 * m - d := by omega
  have h2b : 2 * (((t + d) / 2 : ℕ) : ℤ) = (t : ℤ) + d := by omega
  have hda : (i.val : ℤ) + m * (((t + 2 * m - d) / 2) / m : ℕ) = ((t + 2 * m - d) / 2 : ℕ) :=
    by exact_mod_cast mod_add_div ((t + 2 * m - d) / 2) m
  have hdb : (j.val : ℤ) + m * (((t + d) / 2) / m : ℕ) = ((t + d) / 2 : ℕ) :=
    by exact_mod_cast mod_add_div ((t + d) / 2) m
  have hij : i ≠ j := fun h => by
    rw [congr_arg Fin.val h] at hda
    have hd : (m : ℤ) ∣ d :=
      ⟨1 + ((t + d) / 2 / m : ℕ) - ((t + 2 * m - d) / 2 / m : ℕ), by linarith⟩
    exact Nat.not_dvd_of_pos_of_lt hd1 hd2 (Int.ofNat_dvd.mp hd)
  set u := root (2 * m) (t : ℤ)
  set θ := rp * (d : ℝ) / m
  have hsin : 0 < sin θ := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_iff₀ (Nat.cast_pos.mpr hm)).mpr
      (mul_lt_mul_of_pos_left (by exact_mod_cast hd2) pi_pos))
  have hcu0 : cJ u ≠ 0 := by rw [root_conj]; exact root_ne_zero _ _
  have hve : ∀ (k : Fin m) (ε : ℤ), (ε = -1 ∨ ε = 1) → (2 * (m : ℤ)) ∣ 2 * k.val - t - ε * d →
      regularNGonVertex m k * cJ u = ((cos θ : ℝ) : ℂ) + (ε : ℂ) * ((sin θ : ℝ) : ℂ) * I :=
    fun k ε hε hdv => by
      have hr : regularNGonVertex m k * cJ u = root (2 * m) (ε * d) := by
        rw [vertex_eq_root, root_conj, show root m (k.val : ℤ) = root (2 * m) (2 * k.val) by
          simpa [mul_comm] using (root_mul_right (by norm_num : 2 ≠ 0) m k.val).symm, ← root_add]
        refine (root_eq_iff (by omega : 0 < 2 * m) _ _).mpr ?_
        rw [Nat.cast_mul, cast_ofNat,
          show (2 : ℤ) * k.val + -↑t - ε * d = 2 * k.val - t - ε * d by ring1]
        exact hdv
      have hθe : 2 * rp * (d : ℝ) / ((2 * m : ℕ) : ℝ) = θ := by
        have : (m : ℝ) ≠ 0 := by positivity
        dsimp [θ]; push_cast; field_simp
      have ⟨h1, h2⟩ := root_re_im (N := 2 * m) (ε * d)
      rw [hr]; rcases hε with rfl | rfl
      all_goals simp only [one_mul, neg_one_mul, Int.cast_neg, Int.cast_natCast, Nat.cast_mul,
        cast_ofNat] at h1 h2 hθe ⊢
      · apply Complex.ext
        · simp [h1, ← hθe, neg_div, cos_neg, -Complex.ofReal_cos, -Complex.ofReal_sin]
        · simp [h2, ← hθe, mul_neg, neg_mul, neg_div, Real.sin_neg, -Complex.ofReal_cos,
            -Complex.ofReal_sin]
      · apply Complex.ext
        · simp [h1, ← hθe, -Complex.ofReal_cos, -Complex.ofReal_sin]
        · simp [h2, ← hθe, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hri := hve i (-1) (Or.inl rfl) ⟨1 - ((t + 2 * m - d) / 2 / m : ℕ), by linarith⟩
  have hrj := hve j 1 (Or.inr rfl) ⟨-((t + d) / 2 / m : ℕ), by linarith⟩
  have hparam : ∀ s : ℝ,
      (((1 - s : ℝ) : ℂ) * regularNGonVertex m i + s * regularNGonVertex m j) * cJ u =
        ((cos θ : ℝ) : ℂ) + (((2 * s - 1) * sin θ : ℝ) : ℂ) * I :=
    fun s => by rw [add_mul, mul_assoc, mul_assoc, hri, hrj]; push_cast; ring1
  have hline : regularNGonLine m i j = {z : ℂ | (z * cJ u).re = cos θ} := by
    ext z; refine ⟨fun ⟨s, hs⟩ => by
      dsimp; rw [hs, hparam]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin], fun hre => ?_⟩
    refine ⟨((z * cJ u).im / sin θ + 1) / 2, mul_right_cancel₀ hcu0 ?_⟩
    rw [hparam, show (2 * (((z * cJ u).im / sin θ + 1) / 2) - 1) * sin θ = (z * cJ u).im by
      have := hsin.ne'; field_simp; ring1]
    have hre' : (z * cJ u).re = cos θ := hre
    apply Complex.ext <;> simp [hre', -Complex.ofReal_cos, -Complex.ofReal_sin]
  refine ⟨hij, hline, Set.ext fun z => ?_⟩
  have hsq : ∀ s : ℝ,
      ‖((1 - s : ℝ) : ℂ) * regularNGonVertex m i + s * regularNGonVertex m j‖ ≤ 1 ↔
        0 ≤ s ∧ s ≤ 1 := fun s => by
    have hn : ‖((1 - s : ℝ) : ℂ) * regularNGonVertex m i + s * regularNGonVertex m j‖ ^ 2 =
        cos θ ^ 2 + ((2 * s - 1) * sin θ) ^ 2 := by
      rw [show ‖((1 - s : ℝ) : ℂ) * regularNGonVertex m i + s * regularNGonVertex m j‖ =
        ‖(((1 - s : ℝ) : ℂ) * regularNGonVertex m i + s * regularNGonVertex m j) * cJ u‖ by
          rw [norm_mul, root_conj, root_norm, mul_one], hparam, Complex.sq_norm, normSq_apply]
      simp [sq, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have hcs := Real.sin_sq_add_cos_sq θ
    refine ⟨fun h => ?_, fun ⟨h0, h1⟩ => ?_⟩
    · have hn1 := (sq_le_one_iff₀ (norm_nonneg _)).mpr h
      have hle : (2 * s - 1) ^ 2 ≤ 1 := le_of_not_gt fun hg => by
        linarith [lt_mul_of_one_lt_left (sq_pos_of_pos hsin) hg]
      have ⟨u0, u1⟩ := abs_le_of_sq_le_sq' (by linarith : (2 * s - 1) ^ 2 ≤ 1 ^ 2) zero_le_one
      exact ⟨by linarith, by linarith⟩
    · have hle : (2 * s - 1) ^ 2 ≤ 1 := by
        have : (2 * s - 1) ^ 2 ≤ 1 ^ 2 :=
          sq_le_sq.mpr (by rw [abs_one, abs_le]; exact ⟨by linarith, by linarith⟩)
        linarith
      exact (sq_le_one_iff₀ (norm_nonneg _)).mp
        (by rw [hn]; linarith [mul_le_of_le_one_left (sq_nonneg (sin θ)) hle])
  simp only [segment_eq_image, Set.mem_image, Set.mem_Icc, real_smul]
  refine ⟨fun ⟨s, hs, hz⟩ => ⟨by rw [← hz, hparam]; simp [-Complex.ofReal_cos,
      -Complex.ofReal_sin], hz ▸ (hsq s).mpr hs⟩, fun ⟨hre, hn⟩ => ?_⟩
  obtain ⟨s, rfl⟩ := (Set.ext_iff.mp hline z).mpr hre
  exact ⟨s, (hsq s).mp hn, rfl⟩

private lemma chord_to_support {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    ∃ t < 2 * m, ∃ d : ℕ, 1 ≤ d ∧ d < m ∧ d % 2 = t % 2 ∧
      regularNGonLine m i j =
        {z : ℂ | (z * cJ (root (2 * m) (t : ℤ))).re = cos (rp * (d : ℝ) / (m : ℝ))} ∧
      segment ℝ (regularNGonVertex m i) (regularNGonVertex m j) =
        {z : ℂ | (z * cJ (root (2 * m) (t : ℤ))).re = cos (rp * (d : ℝ) / (m : ℝ)) ∧
          ‖z‖ ≤ 1} := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 i
  wlog hlt : i < j generalizing i j
  · obtain ⟨t, ht, d, d1, d2, dp, hl, hs⟩ :=
      this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    refine ⟨t, ht, d, d1, d2, dp, ?_, by rwa [segment_symm]⟩
    rw [← hl]; ext z
    exact ⟨fun ⟨s, h⟩ => ⟨1 - s, by rw [h]; push_cast; ring1⟩,
      fun ⟨s, h⟩ => ⟨1 - s, by rw [h]; push_cast; ring1⟩⟩
  have := i.isLt; have := j.isLt; have : i.val < j.val := hlt
  have hsp := chord_support_core hm (i.val + j.val) (j.val - i.val)
    (by omega) (by omega) (by omega)
  have hi : (⟨((i.val + j.val + 2 * m - (j.val - i.val)) / 2) % m, mod_lt _ hm⟩ : Fin m) = i :=
    Fin.ext (by dsimp; rw [show (i.val + j.val + 2 * m - (j.val - i.val)) / 2 = i.val + m by omega,
      add_mod_right, mod_eq_of_lt i.isLt])
  have hj : (⟨((i.val + j.val + (j.val - i.val)) / 2) % m, mod_lt _ hm⟩ : Fin m) = j :=
    Fin.ext (by dsimp; rw [show (i.val + j.val + (j.val - i.val)) / 2 = j.val by omega,
      mod_eq_of_lt j.isLt])
  dsimp only at hsp; rw [hi, hj] at hsp
  exact ⟨i.val + j.val, by omega, j.val - i.val, by omega, by omega, by omega, hsp.2.1, hsp.2.2⟩

private lemma seg_sub_halfline {u p q : ℂ} {h : ℝ}
    (hp : (p * cJ u).re = h) (hq : (q * cJ u).re = h) :
    segment ℝ p q ⊆ {z : ℂ | (z * cJ u).re = h} ∧
    (‖p‖ ≤ 1 → ‖q‖ ≤ 1 → segment ℝ p q ⊆ {z : ℂ | (z * cJ u).re = h ∧ ‖z‖ ≤ 1}) := by
  have hlin : ∀ z ∈ segment ℝ p q, (z * cJ u).re = h := fun z hz => by
    rw [segment_eq_image] at hz; obtain ⟨s, _, rfl⟩ := hz
    simp only [real_smul, add_mul, mul_assoc, add_re, re_ofReal_mul, hp, hq]; ring1
  refine ⟨hlin, fun hpn hqn z hz => ⟨hlin z hz, ?_⟩⟩
  rw [segment_eq_image] at hz; obtain ⟨s, hs, rfl⟩ := hz
  simp only [real_smul]
  calc ‖((1 - s : ℝ) : ℂ) * p + (s : ℂ) * q‖
      ≤ ‖((1 - s : ℝ) : ℂ) * p‖ + ‖(s : ℂ) * q‖ := norm_add_le _ _
    _ = |1 - s| * ‖p‖ + |s| * ‖q‖ := by simp only [norm_mul, norm_real, Real.norm_eq_abs]
    _ ≤ (1 - s) * 1 + s * 1 := by
        rw [abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
        exact add_le_add (mul_le_mul_of_nonneg_left hpn (by linarith [hs.2]))
          (mul_le_mul_of_nonneg_left hqn hs.1)
    _ = 1 := by ring1

private lemma unit_normal_unique {p q u₁ u₂ : ℂ} {h₁ h₂ : ℝ} (hpq : p ≠ q)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hp₁ : (p * cJ u₁).re = h₁) (hq₁ : (q * cJ u₁).re = h₁)
    (hp₂ : (p * cJ u₂).re = h₂) (hq₂ : (q * cJ u₂).re = h₂) :
    (u₁ = u₂ ∧ h₁ = h₂) ∨ (u₁ = -u₂ ∧ h₁ = -h₂) := by
  set δ := p - q
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hpq
  have hr1 : (δ * cJ u₁).re = 0 := by simp [δ, sub_mul, hp₁, hq₁]
  have hr2 : (δ * cJ u₂).re = 0 := by simp [δ, sub_mul, hp₂, hq₂]
  have hu₁0 : cJ u₁ ≠ 0 := fun h => by have := congr_arg norm h; simp [hu₁] at this
  set w := (δ * cJ u₂) / (δ * cJ u₁)
  have hwq : w = cJ u₂ / cJ u₁ := mul_div_mul_left _ _ hδ
  have hwim : w.im = 0 := by
    set a := δ * cJ u₂; set b := δ * cJ u₁
    have hab : a = (a.im : ℂ) * I := Complex.ext (by simp [hr2]) (by simp)
    have hbb : b = (b.im : ℂ) * I := Complex.ext (by simp [hr1]) (by simp)
    change (a / b).im = 0
    rw [hab, hbb, mul_div_mul_right _ _ I_ne_zero,
      show (a.im : ℂ) / (b.im : ℂ) = ((a.im / b.im : ℝ) : ℂ) by push_cast; rfl]
    exact ofReal_im _
  have hwn : ‖w‖ = 1 := by rw [hwq, norm_div, norm_conj, norm_conj, hu₂, hu₁, div_one]
  have hpm : w = 1 ∨ w = -1 :=
    unit_eq_pm_one_of_conj hwn (Complex.ext (by simp) (by simp [hwim]))
  rcases hpm with h | h
  · left
    have hu : u₁ = u₂ := cJ.injective ((div_eq_one_iff_eq hu₁0).mp (hwq.symm.trans h)).symm
    exact ⟨hu, by rw [← hp₁, ← hp₂, hu]⟩
  · right
    have hc : cJ u₂ = -cJ u₁ := by
      have := (div_eq_iff hu₁0).mp (hwq.symm.trans h); linear_combination this
    have hu : u₁ = -u₂ := cJ.injective (by rw [map_neg, hc, neg_neg])
    exact ⟨hu, by rw [← hp₁, hu, map_neg, mul_neg, Complex.neg_re, hp₂]⟩

private lemma square_iff_eq_rect (m : ℕ) (P : Finset ℂ) :
    (IsBoundedSquare m P ↔
      ∃ (c u : ℂ) (a : ℝ), 0 < a ∧ ‖u‖ = 1 ∧
        let v : ℕ → ℂ := fun k =>
          c + u * ((if k = 0 ∨ k = 1 then (↑a : ℂ) else -(↑a : ℂ)) +
            (if k = 1 ∨ k = 2 then (↑a : ℂ) else -(↑a : ℂ)) * I)
        (P : Set ℂ) = v '' (range 4 : Set ℕ) ∧
        ∀ k ∈ range 4, ∃ i j : Fin m, i ≠ j ∧
          segment ℝ (v k) (v ((k + 1) % 4)) ⊆
            segment ℝ (regularNGonVertex m i) (regularNGonVertex m j)) ∧
    (IsExtendedSquare m P ↔
      ∃ (c u : ℂ) (a : ℝ), 0 < a ∧ ‖u‖ = 1 ∧
        let v : ℕ → ℂ := fun k =>
          c + u * ((if k = 0 ∨ k = 1 then (↑a : ℂ) else -(↑a : ℂ)) +
            (if k = 1 ∨ k = 2 then (↑a : ℂ) else -(↑a : ℂ)) * I)
        (P : Set ℂ) = v '' (range 4 : Set ℕ) ∧
        ∀ k ∈ range 4, ∃ i j : Fin m, i ≠ j ∧
          segment ℝ (v k) (v ((k + 1) % 4)) ⊆ regularNGonLine m i j) := by
  set s2 : ℝ := Real.sqrt 2
  have hs2p : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2q : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set η : ℂ := ((1 / s2 : ℝ) : ℂ) + ((1 / s2 : ℝ) : ℂ) * I
  have hηn : ‖η‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow]
    rw [Complex.sq_norm, normSq_apply]; dsimp only [η]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]
    have : s2 ≠ 0 := hs2p.ne'; field_simp; linarith
  have hη0 : η ≠ 0 := fun h => by simp [h] at hηn
  have hpow4 : ∀ k ∈ range 4, exp (2 * ↑rp * I * (k : ℂ) / 4) =
      η * (((if k = 0 ∨ k = 1 then (1 : ℂ) else -1) +
        (if k = 1 ∨ k = 2 then (1 : ℂ) else -1) * I) * ((1 / s2 : ℝ) : ℂ)) := by
    intro k hk
    have hr4 : exp (2 * ↑rp * I * (k : ℂ) / 4) = root 4 (k : ℤ) := by simp [root]
    rw [hr4]; have hk4 := mem_range.mp hk
    have : (s2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs2p.ne'
    have hsqc : (s2 : ℂ) ^ 2 = 2 := by exact_mod_cast hs2q
    have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
    interval_cases k
    · rw [Nat.cast_zero, root_zero]; dsimp [η]; push_cast; norm_num
      field_simp; linear_combination hsqc + hI2
    · rw [Nat.cast_one, root_quarter]; dsimp [η]; push_cast; norm_num
      field_simp; linear_combination I * hsqc - hI2
    · rw [Nat.cast_ofNat, show root 4 2 = -1 from root_half (by norm_num : 0 < 2)]
      dsimp [η]; push_cast; norm_num; field_simp; linear_combination -hsqc - hI2
    · have hr3 : root 4 3 = -I := by
        have h := root_add_half (by norm_num : 0 < 2) 1; rw [root_quarter] at h; simpa using h
      rw [Nat.cast_ofNat, hr3]; dsimp [η]; push_cast; norm_num
      field_simp; linear_combination -I * hsqc + hI2
  have hconv : ∀ (E : Fin m → Fin m → Set ℂ),
      (∃ (c u : ℂ) (r : ℝ), 0 < r ∧ ‖u‖ = 1 ∧
        let v : ℕ → ℂ := fun k => c + (↑r : ℂ) * u * exp (2 * ↑rp * I * (↑k : ℂ) / 4)
        (P : Set ℂ) = v '' (range 4 : Set ℕ) ∧
        ∀ k ∈ range 4, ∃ i j : Fin m, i ≠ j ∧ segment ℝ (v k) (v ((k + 1) % 4)) ⊆ E i j) ↔
      (∃ (c u : ℂ) (a : ℝ), 0 < a ∧ ‖u‖ = 1 ∧
        let v : ℕ → ℂ := fun k =>
          c + u * ((if k = 0 ∨ k = 1 then (↑a : ℂ) else -(↑a : ℂ)) +
            (if k = 1 ∨ k = 2 then (↑a : ℂ) else -(↑a : ℂ)) * I)
        (P : Set ℂ) = v '' (range 4 : Set ℕ) ∧
        ∀ k ∈ range 4, ∃ i j : Fin m, i ≠ j ∧ segment ℝ (v k) (v ((k + 1) % 4)) ⊆ E i j) := by
    intro E
    have hveq : ∀ (c u : ℂ) (r : ℝ), ∀ k ∈ range 4,
        c + (↑r : ℂ) * u * exp (2 * ↑rp * I * (↑k : ℂ) / 4) =
          c + (u * η) * ((if k = 0 ∨ k = 1 then ((r / s2 : ℝ) : ℂ) else -((r / s2 : ℝ) : ℂ)) +
            (if k = 1 ∨ k = 2 then ((r / s2 : ℝ) : ℂ) else -((r / s2 : ℝ) : ℂ)) * I) := by
      intro c u r k hk
      rw [hpow4 k hk]; push_cast
      split_ifs <;> ring1
    refine ⟨?_, ?_⟩
    · rintro ⟨c, u, r, hr, hu, hP, he⟩
      refine ⟨c, u * η, r / s2, div_pos hr hs2p, by rw [norm_mul, hu, hηn, mul_one], ?_, ?_⟩
      · rw [hP]; exact Set.image_congr fun k hk => hveq c u r k hk
      · intro k hk
        obtain ⟨i, j, hij, hs⟩ := he k hk
        refine ⟨i, j, hij, ?_⟩
        dsimp only; rwa [← hveq c u r k hk,
          ← hveq c u r ((k + 1) % 4) (mem_range.mpr (mod_lt _ (by norm_num)))]
    · rintro ⟨c, u, a, ha, hu, hP, he⟩
      have hms : a * s2 / s2 = a := mul_div_cancel_right₀ a hs2p.ne'
      have hmd : u / η * η = u := div_mul_cancel₀ u hη0
      refine ⟨c, u / η, a * s2, mul_pos ha hs2p, by rw [norm_div, hu, hηn, div_one], ?_, ?_⟩
      · rw [hP]; refine Set.image_congr fun k hk => ?_
        have e := hveq c (u / η) (a * s2) k hk; rw [hms, hmd] at e; exact e.symm
      · intro k hk
        obtain ⟨i, j, hij, hs⟩ := he k hk
        have e1 := hveq c (u / η) (a * s2) k hk
        have e2 := hveq c (u / η) (a * s2) ((k + 1) % 4) (mem_range.mpr (mod_lt _ (by norm_num)))
        rw [hms, hmd] at e1 e2; exact ⟨i, j, hij, by dsimp only; rwa [e1, e2]⟩
  exact ⟨hconv _, hconv _⟩

private lemma rect_to_support_data {m : ℕ} {c u : ℂ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : ‖u‖ = 1)
    (he : ∀ k ∈ range 4, ∃ i j : Fin m, i ≠ j ∧
      segment ℝ
        (c + u * ((if k = 0 ∨ k = 1 then (↑a : ℂ) else -(↑a : ℂ)) +
          (if k = 1 ∨ k = 2 then (↑b : ℂ) else -(↑b : ℂ)) * I))
        (c + u * ((if (k + 1) % 4 = 0 ∨ (k + 1) % 4 = 1 then (↑a : ℂ) else -(↑a : ℂ)) +
          (if (k + 1) % 4 = 1 ∨ (k + 1) % 4 = 2 then (↑b : ℂ) else -(↑b : ℂ)) * I)) ⊆
      regularNGonLine m i j) :
    ∃ k : ℕ, 1 ≤ k ∧ m = 2 * k ∧ ∃ (t₀ : Fin (4 * k)) (d : Fin 4 → ℕ),
      IsRectSupportTuple k t₀.val d ∧
      u = root (4 * k) (t₀.val : ℤ) ∧
      2 * a = cos (rp * (d 0 : ℝ) / (2 * (k : ℝ))) + cos (rp * (d 2 : ℝ) / (2 * (k : ℝ))) ∧
      2 * b = cos (rp * (d 1 : ℝ) / (2 * (k : ℝ))) + cos (rp * (d 3 : ℝ) / (2 * (k : ℝ))) ∧
      c = u * ((((cos (rp * (d 0 : ℝ) / (2 * (k : ℝ))) -
          cos (rp * (d 2 : ℝ) / (2 * (k : ℝ)))) / 2 : ℝ) : ℂ) +
        (((cos (rp * (d 1 : ℝ) / (2 * (k : ℝ))) -
          cos (rp * (d 3 : ℝ) / (2 * (k : ℝ)))) / 2 : ℝ) : ℂ) * I) := by
  have hm : 1 ≤ m := by
    obtain ⟨i, _, _, _⟩ := he 0 (by simp)
    exact Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 i
  let v : ℕ → ℂ := fun k =>
    c + u * ((if k = 0 ∨ k = 1 then (↑a : ℂ) else -(↑a : ℂ)) +
      (if k = 1 ∨ k = 2 then (↑b : ℂ) else -(↑b : ℂ)) * I)
  let w : Fin 4 → ℂ := fun j => u * I ^ j.val
  let h : Fin 4 → ℝ := fun j => (c * cJ (w j)).re + (if j.val % 2 = 0 then a else b)
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
  have hucu : u * cJ u = 1 := by rw [mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  have hedge : ∀ j : Fin 4, v j.val ≠ v ((j.val + 1) % 4) ∧ ‖w j‖ = 1 ∧
      (v j.val * cJ (w j)).re = h j ∧ (v ((j.val + 1) % 4) * cJ (w j)).re = h j := by
    intro j
    have hwn : ‖w j‖ = 1 := by simp [w, hu]
    have hprod : ∀ x y : ℝ, (u * ((x : ℂ) + (y : ℂ) * I) * cJ (w j)).re =
        match j.val with | 0 => x | 1 => y | 2 => -x | _ => -y := fun x y => by
      have : u * ((x : ℂ) + (y : ℂ) * I) * cJ (w j) =
          (u * cJ u) * (((x : ℂ) + (y : ℂ) * I) * cJ (I ^ j.val)) := by
        dsimp [w]; rw [map_mul]; ring1
      rw [this, hucu, one_mul]
      fin_cases j <;> simp [pow_succ]
    refine ⟨fun heq => ?_, hwn, ?_, ?_⟩
    · have h0 := mul_left_cancel₀ hu0 (add_left_cancel heq)
      fin_cases j
      · have := congr_arg Complex.im h0; simp at this; linarith
      · have := congr_arg Complex.re h0; simp at this; linarith
      · have := congr_arg Complex.im h0; simp at this; linarith
      · have := congr_arg Complex.re h0; simp at this; linarith
    · dsimp only [v, h]; rw [add_mul, add_re]; congr 1
      fin_cases j
      · have e := hprod a (-b); rw [Complex.ofReal_neg] at e; simpa using e
      · simpa using hprod a b
      · have e := hprod (-a) b; rw [Complex.ofReal_neg, neg_neg] at e; simpa using e
      · have e := hprod (-a) (-b)
        rw [Complex.ofReal_neg, Complex.ofReal_neg, neg_neg] at e; simpa using e
    · dsimp only [v, h]; rw [add_mul, add_re]; congr 1
      fin_cases j
      · simpa using hprod a b
      · have e := hprod (-a) b; rw [Complex.ofReal_neg] at e; simpa using e
      · have e := hprod (-a) (-b)
        rw [Complex.ofReal_neg, Complex.ofReal_neg, neg_neg] at e; simpa using e
      · have e := hprod a (-b); rw [Complex.ofReal_neg, neg_neg] at e; simpa using e
  have hsupp : ∀ j : Fin 4, ∃ t < 2 * m, ∃ d : ℕ, 1 ≤ d ∧ d < m ∧ d % 2 = t % 2 ∧
      w j = root (2 * m) (t : ℤ) ∧ h j = cos (rp * (d : ℝ) / (m : ℝ)) := fun j => by
    obtain ⟨i₁, i₂, hij, hsub⟩ := he j.val (mem_range.mpr j.isLt)
    obtain ⟨t, ht, d, hd1, hd2, hpar, hline, _⟩ := chord_to_support hij
    have hp : (v j.val * cJ (root (2 * m) (t : ℤ))).re = cos (rp * (d : ℝ) / (m : ℝ)) := by
      have hm := hsub (left_mem_segment ℝ _ _); rwa [hline] at hm
    have hq : (v ((j.val + 1) % 4) * cJ (root (2 * m) (t : ℤ))).re =
        cos (rp * (d : ℝ) / (m : ℝ)) := by
      have hm := hsub (right_mem_segment ℝ _ _); rwa [hline] at hm
    have ⟨hne, hwn, hp1, hq1⟩ := hedge j
    rcases unit_normal_unique hne hwn (root_norm _ _) hp1 hq1 hp hq with ⟨eu, eh⟩ | ⟨eu, eh⟩
    · exact ⟨t, ht, d, hd1, hd2, hpar, eu, eh⟩
    · refine ⟨(t + m) % (2 * m), mod_lt _ (by omega), m - d, by omega, by omega,
        by rw [Nat.mod_mod_of_dvd _ ⟨m, by ring1⟩]; omega, ?_, ?_⟩
      · rw [eu, ← root_add_half (by omega : 0 < m)]
        exact (root_eq_iff (by omega) _ _).mpr ⟨((t + m) / (2 * m) : ℕ), by
          have h : ((t + m) % (2 * m) + 2 * m * ((t + m) / (2 * m)) : ℤ) =
            ((t + m : ℕ) : ℤ) := by exact_mod_cast mod_add_div (t + m) (2 * m)
          push_cast at h ⊢; linarith⟩
      · rw [eh, ← cos_pi_sub_div (by omega) hd2.le]
  choose tf htf df hdf1 hdf2 hparf hwf hhf using hsupp
  have heven : 2 ∣ m := by
    have h01 : root (2 * m) (tf 1 : ℤ) = root (2 * m) (tf 0 : ℤ) * I := by
      rw [← hwf 1, ← hwf 0]; simp [w]
    have hr : root (4 * m) (2 * (tf 1 : ℤ)) = root (4 * m) (2 * (tf 0 : ℤ) + (m : ℤ)) := by
      have h2c : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
      rw [show 4 * m = 2 * (2 * m) by ring1, h2c, root_mul_left (by norm_num : (2 : ℕ) ≠ 0),
        root_add, root_mul_left (by norm_num : (2 : ℕ) ≠ 0),
        show root (2 * (2 * m)) (m : ℤ) = root 4 1 by
          rw [show 2 * (2 * m) = 4 * m by ring1]
          simpa using root_mul_right (by omega : m ≠ 0) 4 1, root_quarter]
      exact h01
    obtain ⟨q, hq⟩ := (root_eq_iff (by omega) _ _).mp hr
    have : (2 : ℤ) ∣ (m : ℤ) := ⟨tf 1 - tf 0 - 2 * (m : ℤ) * q, by push_cast at hq; linarith⟩
    exact_mod_cast this
  obtain ⟨k, rfl⟩ := heven
  have hk : 1 ≤ k := by omega
  have htf_eq : ∀ j : Fin 4, tf j = (tf 0 + k * j.val) % (4 * k) := fun j => by
    have hIj : I ^ j.val = root (4 * k) ((k * j.val : ℕ) : ℤ) := by
      rw [← root_quarter, root_pow, one_mul, show 4 * k = k * 4 by ring1,
        ← root_mul_left (by omega : k ≠ 0) 4 (j.val : ℤ)]; push_cast; rfl
    have hr : root (4 * k) (tf j : ℤ) = root (4 * k) (((tf 0 + k * j.val : ℕ) : ℤ)) := by
      have ewj := hwf j; have ew0 := hwf 0
      dsimp [w] at ewj ew0; simp only [pow_zero, mul_one] at ew0
      rw [show 2 * (2 * k) = 4 * k by ring1] at ewj ew0
      rw [← ewj, ew0, hIj, ← root_add]
      push_cast; rfl
    obtain ⟨q, hq⟩ := (root_eq_iff (by omega) _ _).mp hr
    have hlt := htf j
    have hmod : (tf j : ℤ) % (4 * k) = ((tf 0 + k * j.val : ℕ) : ℤ) % (4 * k) := by
      rw [show (tf j : ℤ) = ((tf 0 + k * j.val : ℕ) : ℤ) + q * (4 * (k : ℤ)) by
        push_cast at hq ⊢; linarith, add_mul_emod_self_right]
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hmod
    exact_mod_cast hmod
  have h2a : 2 * a = h 0 + h 2 := by
    dsimp [h, w]; simp only [pow_zero, mul_one, show (I : ℂ) ^ 2 = -1 from Complex.I_sq,
      mul_neg, map_neg, Complex.neg_re]; norm_num; ring1
  have h2b : 2 * b = h 1 + h 3 := by
    dsimp [h, w]; simp only [pow_one, show (I : ℂ) ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring1,
      mul_neg, map_neg, Complex.neg_re]; norm_num; ring1
  have h2kc : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring1
  have hd02 : df 0 + df 2 < 2 * k := (cos_add_pos_iff (m := 2 * k) (by omega)
    (hdf2 0).le (hdf2 2).le).mp (by rw [← hhf 0, ← hhf 2]; linarith)
  have hd13 : df 1 + df 3 < 2 * k := (cos_add_pos_iff (m := 2 * k) (by omega)
    (hdf2 1).le (hdf2 3).le).mp (by rw [← hhf 1, ← hhf 3]; linarith)
  have hre0 : (c * cJ u).re = (h 0 - h 2) / 2 := by
    dsimp [h, w]; norm_num; ring1
  have him0 : (c * cJ u).im = (h 1 - h 3) / 2 := by
    have hci : (c * cJ (u * I)).re = (c * cJ u).im := by
      rw [map_mul, Complex.conj_I, ← mul_assoc, mul_neg, Complex.neg_re,
        Complex.mul_I_re, neg_neg]
    have hci3 : (c * cJ (u * I ^ 3)).re = -(c * cJ u).im := by
      rw [show (I : ℂ) ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring1,
        mul_neg, map_neg, mul_neg, Complex.neg_re, hci]
    dsimp [h, w]; rw [pow_one, hci, hci3]; norm_num; ring1
  have hceq : c = u * ((((h 0 - h 2) / 2 : ℝ) : ℂ) + (((h 1 - h 3) / 2 : ℝ) : ℂ) * I) := by
    have hcu : c * cJ u = (((h 0 - h 2) / 2 : ℝ) : ℂ) + (((h 1 - h 3) / 2 : ℝ) : ℂ) * I :=
      Complex.ext (by simp [hre0]) (by simp [him0])
    calc c = c * (u * cJ u) := by rw [hucu, mul_one]
      _ = u * (c * cJ u) := by ring1
      _ = _ := by rw [hcu]
  have hpar_j : ∀ j : Fin 4, df j % 2 = (tf 0 + k * j.val) % 2 := fun j => by
    rw [hparf j, htf_eq j]
    rw [Nat.mod_mod_of_dvd _ ⟨2 * k, by ring1⟩]
  refine ⟨k, hk, rfl, ⟨tf 0, by have := htf 0; omega⟩, df,
    ⟨fun j => ⟨hdf1 j, hdf2 j⟩, by simpa using hpar_j 0,
      by have h := hpar_j 2; rwa [Fin.val_two, mul_comm, Nat.add_mul_mod_self_left] at h,
      by simpa using hpar_j 1,
      by have h := hpar_j 3; rw [show (3 : Fin 4).val = 3 from rfl,
           show tf 0 + k * 3 = tf 0 + k + 2 * k by ring1, Nat.add_mul_mod_self_left] at h
         exact h, hd02, hd13⟩,
    by simpa [w, show 2 * (2 * k) = 4 * k by ring1] using hwf 0,
    by rw [h2a, hhf 0, hhf 2, h2kc], by rw [h2b, hhf 1, hhf 3, h2kc],
    by simpa only [hhf, h2kc] using hceq⟩

/-- **Theorem 2 (Divisibility Obstruction for `4 ∤ m`).** For every `m : ℕ` with `¬ 4 ∣ m`
(both odd `m` and `m ≡ 2 (mod 4)`), no square is formed by the extended side and diagonal lines of
a regular `m`-gon, and in particular no square is bounded by its sides and diagonals. -/
theorem boundedSquare_empty_of_not_dvd {m : ℕ} (h4 : ¬ 4 ∣ m) (P : Finset ℂ) :
    ¬ IsBoundedSquare m P ∧ ¬ IsExtendedSquare m P := by
  have hno_ext : ¬ IsExtendedSquare m P := fun hext => by
    obtain ⟨c, u, a, ha, hu, _, he⟩ := (square_iff_eq_rect m P).2.mp hext
    obtain ⟨k, hk, rfl, t₀, d, hrect, _, h2a, h2b, _⟩ := rect_to_support_data ha ha hu he
    have hk_odd : k % 2 = 1 := by omega
    have h4k : 0 < 4 * k := by omega
    have hcos_to_root : ∀ j : Fin 4,
        ((2 * cos (rp * (d j : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ) =
          (root (4 * k) 1) ^ (d j) + (root (4 * k) 1) ^ (4 * k - d j) := fun j => by
      have hdlt := (hrect.1 j).2
      rw [root_pow, root_pow, one_mul, one_mul,
        show root (4 * k) (((4 * k - d j : ℕ) : ℤ)) = root (4 * k) (-(d j : ℤ)) from
          (root_eq_iff h4k _ _).mpr ⟨1, by omega⟩,
        show 4 * k = 2 * (2 * k) by ring1, root_two_mul_add_neg (by omega)]
      push_cast; rfl
    let Q : Polynomial ℚ :=
      X ^ (d 0) + X ^ (4 * k - d 0) + X ^ (d 2) + X ^ (4 * k - d 2) -
        (X ^ (d 1) + X ^ (4 * k - d 1) + X ^ (d 3) + X ^ (4 * k - d 3))
    have hQ0 : aeval (root (4 * k) 1) Q = 0 := by
      simp only [Q, map_sub, map_add, map_pow, aeval_X]
      have h0 := hcos_to_root 0; have h1 := hcos_to_root 1
      have h2 := hcos_to_root 2; have h3 := hcos_to_root 3
      have heq_c : ((2 * cos (rp * (d 0 : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ) +
          ((2 * cos (rp * (d 2 : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ) -
          (((2 * cos (rp * (d 1 : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ) +
           ((2 * cos (rp * (d 3 : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ)) = 0 := by
        exact_mod_cast (show 2 * cos (rp * (d 0 : ℝ) / (2 * (k : ℝ))) +
          2 * cos (rp * (d 2 : ℝ) / (2 * (k : ℝ))) -
          (2 * cos (rp * (d 1 : ℝ) / (2 * (k : ℝ))) +
           2 * cos (rp * (d 3 : ℝ) / (2 * (k : ℝ)))) = 0 by linarith)
      linear_combination heq_c - h0 - h2 + h1 + h3
    have hcop : Coprime (2 * k + 1) (4 * k) := Nat.coprime_mul_iff_right.mpr
      ⟨(prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.pow_right 2,
       by rcases eq_or_ne k 1 with rfl | _
          · norm_num
          · rw [Coprime, Nat.gcd_comm, Nat.gcd_rec,
              show 2 * k + 1 = 1 + k * 2 by ring1, add_mul_mod_self_left,
              mod_eq_of_lt (by omega), Nat.gcd_one_left]⟩
    have hQK := galois_conj_aeval h4k Q hQ0 hcop
    have hflip : ∀ e : ℕ, ((root (4 * k) 1) ^ (2 * k + 1)) ^ e =
        (if e % 2 = 0 then (1 : ℂ) else -1) * (root (4 * k) 1) ^ e := fun e => by
      rw [← pow_mul, root_pow, root_pow, one_mul, one_mul,
        show (((2 * k + 1) * e : ℕ) : ℤ) = (e : ℤ) + (e : ℤ) * ((2 * k : ℕ) : ℤ) by
          push_cast; ring1, root_add, mul_comm (root (4 * k) (e : ℤ))]
      congr 1
      by_cases he0 : e % 2 = 0
      · rw [if_pos he0]; refine (root_eq_one_iff h4k _).mpr ⟨(e / 2 : ℕ), by
          have he2 : (e : ℤ) = 2 * ((e / 2 : ℕ) : ℤ) := by
            exact_mod_cast (show e = 2 * (e / 2) by omega)
          rw [he2]; push_cast; ring1⟩
      · rw [if_neg he0, show 4 * k = 2 * (2 * k) by ring1, ← root_half (by omega : 0 < 2 * k)]
        refine (root_eq_iff (by omega) _ _).mpr ⟨(e / 2 : ℕ), by
          have he2 : (e : ℤ) = 2 * ((e / 2 : ℕ) : ℤ) + 1 := by
            exact_mod_cast (show e = 2 * (e / 2) + 1 by omega)
          rw [he2]; push_cast; ring1⟩
    simp only [Q, map_sub, map_add, map_pow, aeval_X, hflip] at hQK
    have p0 := hrect.2.1; have p2 := hrect.2.2.1
    have p1 := hrect.2.2.2.1; have p3 := hrect.2.2.2.2.1
    have b0 := (hrect.1 0).2; have b1 := (hrect.1 1).2
    have b2 := (hrect.1 2).2; have b3 := (hrect.1 3).2
    have hsum4 : ((root (4 * k) 1) ^ d 0 + (root (4 * k) 1) ^ (4 * k - d 0)) +
        ((root (4 * k) 1) ^ d 2 + (root (4 * k) 1) ^ (4 * k - d 2)) +
        ((root (4 * k) 1) ^ d 1 + (root (4 * k) 1) ^ (4 * k - d 1)) +
        ((root (4 * k) 1) ^ d 3 + (root (4 * k) 1) ^ (4 * k - d 3)) = 0 := by
      by_cases ht : t₀.val % 2 = 0
      · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hQK
        linear_combination hQK
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)] at hQK
        linear_combination -hQK
    rw [← hcos_to_root 0, ← hcos_to_root 2, ← hcos_to_root 1, ← hcos_to_root 3] at hsum4
    have hre := congr_arg Complex.re hsum4
    simp only [add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  refine ⟨fun ⟨c, u, r, hr, hu, hP, he⟩ => hno_ext ⟨c, u, r, hr, hu, hP, fun k hk => ?_⟩, hno_ext⟩
  obtain ⟨i, j, hij, hs⟩ := he k hk
  exact ⟨i, j, hij, hs.trans (segment_sub_line m i j)⟩

private lemma cos_sq_sum_le_one_iff {k a b : ℕ} (hk : 1 ≤ k) (ha : a ≤ 2 * k) (hb : b ≤ 2 * k) :
    cos (rp * (a : ℝ) / (2 * (k : ℝ))) ^ 2 + cos (rp * (b : ℝ) / (2 * (k : ℝ))) ^ 2 ≤ 1 ↔
      k ≤ a + b ∧ a + b ≤ 3 * k ∧ a ≤ b + k ∧ b ≤ a + k := by
  have hk' : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  set α := rp * (a : ℝ) / (2 * (k : ℝ))
  set β := rp * (b : ℝ) / (2 * (k : ℝ))
  have hiff1 : cos α ^ 2 + cos β ^ 2 ≤ 1 ↔ |cos α| ≤ sin β := by
    have hsin0 : 0 ≤ sin β := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      ((div_le_iff₀ hk').mpr (by
        have : (b : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hb
        exact mul_le_mul_of_nonneg_left this pi_pos.le))
    have hcs := Real.sin_sq_add_cos_sq β
    have hiff : cos α ^ 2 + cos β ^ 2 ≤ 1 ↔ |cos α| ^ 2 ≤ sin β ^ 2 := by
      rw [sq_abs]; constructor <;> intro h <;> linarith
    rw [hiff, sq_le_sq, abs_abs, abs_of_nonneg hsin0]
  have hcos_le : ∀ x y : ℝ, 0 ≤ x → x ≤ rp → 0 ≤ y → y ≤ rp → (cos y ≤ cos x ↔ x ≤ y) :=
    fun x y hx0 hx1 hy0 hy1 => by
      have hm1 : x ∈ Set.Icc 0 rp := ⟨hx0, hx1⟩
      have hm2 : y ∈ Set.Icc 0 rp := ⟨hy0, hy1⟩
      exact ⟨fun h => le_of_not_gt fun hgt => not_lt_of_ge h (strictAntiOn_cos hm2 hm1 hgt),
        fun h => by rcases eq_or_lt_of_le h with rfl | hlt
                    · exact le_rfl
                    · exact (strictAntiOn_cos hm1 hm2 hlt).le⟩
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ rp := (div_le_iff₀ hk').mpr (by
    have : (a : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast ha
    calc rp * (a : ℝ) ≤ rp * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left this pi_pos.le)
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ rp := (div_le_iff₀ hk').mpr
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hb) pi_pos.le)
  set γ := |rp / 2 - β|
  have hsinβ : sin β = cos γ := by
    dsimp [γ]; by_cases hle : β ≤ rp / 2
    · rw [abs_of_nonneg (by linarith), Real.cos_pi_div_two_sub]
    · rw [abs_of_neg (by linarith), neg_sub, ← cos_neg, neg_sub, Real.cos_pi_div_two_sub]
  have hγ0 : 0 ≤ γ := abs_nonneg _
  have hγ1 : γ ≤ rp := by dsimp [γ]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
  rw [hiff1, hsinβ, abs_le]
  have hpos_iff : cos α ≤ cos γ ↔ γ ≤ α := hcos_le γ α hγ0 hγ1 hα0 hα1
  have hneg_iff : -cos γ ≤ cos α ↔ α ≤ rp - γ := by
    rw [← cos_pi_sub γ, hcos_le α (rp - γ) hα0 hα1 (by linarith) (by linarith)]
  have heq1 : (cos α ≤ cos γ ∧ -cos γ ≤ cos α) ↔
      rp / 2 ≤ α + β ∧ α + β ≤ 3 * rp / 2 ∧ α ≤ β + rp / 2 ∧ β ≤ α + rp / 2 := by
    rw [hpos_iff, hneg_iff]; dsimp [γ]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2, h3, h4⟩ => ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩⟩
    · have ⟨l1, l2⟩ := abs_le.mp h1
      have ⟨l3, l4⟩ := abs_le.mp (show |rp / 2 - β| ≤ rp - α by linarith)
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have : |rp / 2 - β| ≤ rp - α := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
  have hlin : ∀ (x y : ℝ), (rp * x ≤ rp * y ↔ x ≤ y) := fun x y =>
    mul_le_mul_iff_right₀ pi_pos
  have hsc : (rp / 2 ≤ α + β ∧ α + β ≤ 3 * rp / 2 ∧ α ≤ β + rp / 2 ∧ β ≤ α + rp / 2) ↔
      ((k : ℝ) ≤ (a : ℝ) + (b : ℝ) ∧ (a : ℝ) + (b : ℝ) ≤ 3 * (k : ℝ) ∧
        (a : ℝ) ≤ (b : ℝ) + (k : ℝ) ∧ (b : ℝ) ≤ (a : ℝ) + (k : ℝ)) := by
    have h1 : rp / 2 ≤ α + β ↔ rp * (k : ℝ) ≤ rp * ((a : ℝ) + (b : ℝ)) := by
      dsimp [α, β]; rw [← add_div, le_div_iff₀ hk']; constructor <;> intro h <;> linarith
    have h2 : α + β ≤ 3 * rp / 2 ↔ rp * ((a : ℝ) + (b : ℝ)) ≤ rp * (3 * (k : ℝ)) := by
      dsimp [α, β]; rw [← add_div, div_le_iff₀ hk']; constructor <;> intro h <;> linarith
    have h3 : α ≤ β + rp / 2 ↔ rp * (a : ℝ) ≤ rp * ((b : ℝ) + (k : ℝ)) := by
      dsimp [α, β]
      rw [show rp * (b : ℝ) / (2 * (k : ℝ)) + rp / 2 =
        (rp * (b : ℝ) + rp * (k : ℝ)) / (2 * (k : ℝ)) by field_simp,
        div_le_div_iff_of_pos_right hk']
      constructor <;> intro h <;> linarith
    have h4 : β ≤ α + rp / 2 ↔ rp * (b : ℝ) ≤ rp * ((a : ℝ) + (k : ℝ)) := by
      dsimp [α, β]
      rw [show rp * (a : ℝ) / (2 * (k : ℝ)) + rp / 2 =
        (rp * (a : ℝ) + rp * (k : ℝ)) / (2 * (k : ℝ)) by field_simp,
        div_le_div_iff_of_pos_right hk']
      constructor <;> intro h <;> linarith
    rw [h1, h2, h3, h4, hlin, hlin, hlin, hlin]
  rw [show -cos γ ≤ cos α ∧ cos α ≤ cos γ ↔ cos α ≤ cos γ ∧ -cos γ ≤ cos α from and_comm,
    heq1, hsc]
  exact_mod_cast Iff.rfl

private noncomputable def rectFromTuple (k : ℕ) (t₀ : Fin (4 * k)) (d : Fin 4 → ℕ) :
    Finset ℂ :=
  let h : Fin 4 → ℝ := fun j => cos (rp * (d j : ℝ) / (2 * (k : ℝ)))
  let u : ℂ := root (4 * k) (t₀.val : ℤ)
  (range 4).image fun r =>
    u * ((if r = 0 ∨ r = 1 then (h 0 : ℂ) else -(h 2 : ℂ)) +
      (if r = 1 ∨ r = 2 then (h 1 : ℂ) else -(h 3 : ℂ)) * I)

private lemma rectFromTuple_eq_iff {k : ℕ} (hk : 1 ≤ k)
    (t₀ : Fin (4 * k)) (d : Fin 4 → ℕ) (hd : IsRectSupportTuple k t₀.val d)
    (h12 : -cos (rp * (d 2 : ℝ) / (2 * (k : ℝ))) < cos (rp * (d 0 : ℝ) / (2 * (k : ℝ))))
    (h13 : -cos (rp * (d 3 : ℝ) / (2 * (k : ℝ))) < cos (rp * (d 1 : ℝ) / (2 * (k : ℝ))))
    (hmem_P : ∀ z : ℂ, z ∈ rectFromTuple k t₀ d ↔
      ((z * cJ (root (4 * k) (t₀.val : ℤ))).re = cos (rp * (d 0 : ℝ) / (2 * (k : ℝ))) ∨
        (z * cJ (root (4 * k) (t₀.val : ℤ))).re = -cos (rp * (d 2 : ℝ) / (2 * (k : ℝ)))) ∧
      ((z * cJ (root (4 * k) (t₀.val : ℤ))).im = cos (rp * (d 1 : ℝ) / (2 * (k : ℝ))) ∨
        (z * cJ (root (4 * k) (t₀.val : ℤ))).im = -cos (rp * (d 3 : ℝ) / (2 * (k : ℝ)))))
    (t₁ : Fin (4 * k)) (d₁ : Fin 4 → ℕ) (hd₁ : IsRectSupportTuple k t₁.val d₁) :
    rectFromTuple k t₀ d = rectFromTuple k t₁ d₁ ↔
      ∃ s : Fin 4, t₁.val = (t₀.val + k * s.val) % (4 * k) ∧
        ∀ j : Fin 4, d₁ j = d (j + s) := by
  let h : Fin 4 → ℝ := fun j => cos (rp * (d j : ℝ) / (2 * (k : ℝ)))
  let u : ℂ := root (4 * k) (t₀.val : ℤ)
  have h2kc : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring1
  have hucu : u * cJ u = 1 := by rw [mul_conj, Complex.normSq_eq_norm_sq, root_norm]; simp
  let h₁ : Fin 4 → ℝ := fun j => cos (rp * (d₁ j : ℝ) / (2 * (k : ℝ)))
  let u₁ : ℂ := root (4 * k) (t₁.val : ℤ)
  have h₁02 : -h₁ 2 < h₁ 0 := by
    have := (cos_add_pos_iff (m := 2 * k) (by omega)
      (hd₁.1 0).2.le (hd₁.1 2).2.le).mpr hd₁.2.2.2.2.2.1
    dsimp [h₁]; rw [← h2kc]; linarith
  have h₁13 : -h₁ 3 < h₁ 1 := by
    have := (cos_add_pos_iff (m := 2 * k) (by omega)
      (hd₁.1 1).2.le (hd₁.1 3).2.le).mpr hd₁.2.2.2.2.2.2
    dsimp [h₁]; rw [← h2kc]; linarith
  have hucu₁ : u₁ * cJ u₁ = 1 := by rw [mul_conj, Complex.normSq_eq_norm_sq, root_norm]; simp
  have hmem₁ : ∀ z : ℂ, z ∈ rectFromTuple k t₁ d₁ ↔
      ((z * cJ u₁).re = h₁ 0 ∨ (z * cJ u₁).re = -h₁ 2) ∧
      ((z * cJ u₁).im = h₁ 1 ∨ (z * cJ u₁).im = -h₁ 3) := fun z => by
    simp only [rectFromTuple, mem_image, mem_range]
    refine ⟨?_, fun ⟨hx, hy⟩ => ?_⟩
    · rintro ⟨r, hr, rfl⟩
      have hc : ∀ x y : ℝ, (u₁ * ((x : ℂ) + (y : ℂ) * I) * cJ u₁).re = x ∧
          (u₁ * ((x : ℂ) + (y : ℂ) * I) * cJ u₁).im = y := fun x y => by
        rw [show u₁ * ((x : ℂ) + (y : ℂ) * I) * cJ u₁ =
          (u₁ * cJ u₁) * ((x : ℂ) + (y : ℂ) * I) by ring1, hucu₁, one_mul]; simp
      interval_cases r
      · have e := hc (h₁ 0) (-h₁ 3); rw [Complex.ofReal_neg] at e
        dsimp only [u₁, h₁] at e; simpa using And.intro (Or.inl e.1) (Or.inr e.2)
      · have e := hc (h₁ 0) (h₁ 1)
        dsimp only [u₁, h₁] at e; simpa using And.intro (Or.inl e.1) (Or.inl e.2)
      · have e := hc (-h₁ 2) (h₁ 1); rw [Complex.ofReal_neg] at e
        dsimp only [u₁, h₁] at e; simpa using And.intro (Or.inr e.1) (Or.inl e.2)
      · have e := hc (-h₁ 2) (-h₁ 3); rw [Complex.ofReal_neg, Complex.ofReal_neg] at e
        dsimp only [u₁, h₁] at e; simpa using And.intro (Or.inr e.1) (Or.inr e.2)
    · have hrec : ∀ x y : ℝ, (z * cJ u₁).re = x → (z * cJ u₁).im = y →
          u₁ * ((x : ℂ) + (y : ℂ) * I) = z := fun x y ex ey => by
        have : z * cJ u₁ = (x : ℂ) + (y : ℂ) * I := Complex.ext (by simp [ex]) (by simp [ey])
        rw [← this]; calc u₁ * (z * cJ u₁) = z * (u₁ * cJ u₁) := by ring1
          _ = z := by rw [hucu₁, mul_one]
      rcases hx with ex | ex <;> rcases hy with ey | ey
      · refine ⟨1, by norm_num, ?_⟩
        have e := hrec (h₁ 0) (h₁ 1) ex ey; dsimp only [u₁, h₁] at e; simpa using e
      · refine ⟨0, by norm_num, ?_⟩
        have e := hrec (h₁ 0) (-h₁ 3) ex ey
        rw [Complex.ofReal_neg] at e; dsimp only [u₁, h₁] at e; simpa using e
      · refine ⟨2, by norm_num, ?_⟩
        have e := hrec (-h₁ 2) (h₁ 1) ex ey
        rw [Complex.ofReal_neg] at e; dsimp only [u₁, h₁] at e; simpa using e
      · refine ⟨3, by norm_num, ?_⟩
        have e := hrec (-h₁ 2) (-h₁ 3) ex ey
        rw [Complex.ofReal_neg, Complex.ofReal_neg] at e; dsimp only [u₁, h₁] at e
        simpa using e
  have hrot_coord : ∀ (z : ℂ) (q : ℂ), ‖q‖ = 1 →
      (q.re = 0 ∨ q.im = 0) → True := fun _ _ _ _ => trivial
  refine ⟨fun heq => ?_, ?_⟩
  · set q : ℂ := u * cJ u₁
    have hqn : ‖q‖ = 1 := by simp [q, u, u₁, root_norm]
    have hmulq : ∀ x y : ℝ,
        (u * ((x : ℂ) + (y : ℂ) * I) * cJ u₁).re = x * q.re - y * q.im ∧
        (u * ((x : ℂ) + (y : ℂ) * I) * cJ u₁).im = x * q.im + y * q.re := fun x y => by
      have : u * ((x : ℂ) + (y : ℂ) * I) * cJ u₁ = ((x : ℂ) + (y : ℂ) * I) * q := by
        dsimp [q]; ring1
      rw [this]; simp [Complex.mul_re, Complex.mul_im]
    have hm_all : ∀ x y : ℝ, (x = h 0 ∨ x = -h 2) → (y = h 1 ∨ y = -h 3) →
        (x * q.re - y * q.im = h₁ 0 ∨ x * q.re - y * q.im = -h₁ 2) := fun x y hx hy => by
      have hz : u * ((x : ℂ) + (y : ℂ) * I) ∈ rectFromTuple k t₁ d₁ := by
        rw [← heq, hmem_P]
        rw [show u * ((x : ℂ) + (y : ℂ) * I) * cJ u =
          (u * cJ u) * ((x : ℂ) + (y : ℂ) * I) by ring1, hucu, one_mul]; simpa using ⟨hx, hy⟩
      have hz1 := ((hmem₁ _).mp hz).1; rwa [(hmulq x y).1] at hz1
    have hm_im : ∀ x y : ℝ, (x = h 0 ∨ x = -h 2) → (y = h 1 ∨ y = -h 3) →
        (x * q.im + y * q.re = h₁ 1 ∨ x * q.im + y * q.re = -h₁ 3) := fun x y hx hy => by
      have hz : u * ((x : ℂ) + (y : ℂ) * I) ∈ rectFromTuple k t₁ d₁ := by
        rw [← heq, hmem_P]
        rw [show u * ((x : ℂ) + (y : ℂ) * I) * cJ u =
          (u * cJ u) * ((x : ℂ) + (y : ℂ) * I) by ring1, hucu, one_mul]; simpa using ⟨hx, hy⟩
      have hz2 := ((hmem₁ _).mp hz).2; rwa [(hmulq x y).2] at hz2
    have hq_axis : q.re = 0 ∨ q.im = 0 := by
      by_contra hboth; push Not at hboth
      have a00 := hm_all (h 0) (h 1) (Or.inl rfl) (Or.inl rfl)
      have a01 := hm_all (h 0) (-h 3) (Or.inl rfl) (Or.inr rfl)
      have a10 := hm_all (-h 2) (h 1) (Or.inr rfl) (Or.inl rfl)
      have a11 := hm_all (-h 2) (-h 3) (Or.inr rfl) (Or.inr rfl)
      have dx : (h 0 + h 2) * q.re ≠ 0 := mul_ne_zero (by linarith) hboth.1
      have dy : (h 1 + h 3) * q.im ≠ 0 := mul_ne_zero (by linarith) hboth.2
      rcases a00 with e1 | e1 <;> rcases a01 with e2 | e2 <;>
        rcases a10 with e3 | e3 <;> rcases a11 with e4 | e4 <;>
        first | exact dx (by linarith) | exact dy (by linarith)
    have hq4 : ∃ s : Fin 4, q = (-I) ^ s.val := by
      have hqsq : q.re ^ 2 + q.im ^ 2 = 1 := by
        have := Complex.sq_norm q; rw [hqn, one_pow, normSq_apply] at this; linarith
      rcases hq_axis with hre0 | him0
      · rw [hre0, zero_pow (by norm_num), zero_add] at hqsq
        rcases sq_eq_one_iff.mp hqsq with h1 | h1
        · exact ⟨3, Complex.ext (by simp [hre0, pow_succ]) (by simp [h1, pow_succ])⟩
        · exact ⟨1, Complex.ext (by simp [hre0]) (by simp [h1])⟩
      · rw [him0, zero_pow (by norm_num), add_zero] at hqsq
        rcases sq_eq_one_iff.mp hqsq with h1 | h1
        · exact ⟨0, Complex.ext (by simp [h1]) (by simp [him0])⟩
        · exact ⟨2, Complex.ext (by simp [h1, pow_succ]) (by simp [him0, pow_succ])⟩
    obtain ⟨s, hqs⟩ := hq4
    have hu1_eq : u₁ = u * I ^ s.val := by
      have h1 : u = q * u₁ := by dsimp [q]; rw [mul_assoc, mul_comm (cJ u₁), hucu₁, mul_one]
      have h2 : (-I : ℂ) ^ s.val * I ^ s.val = 1 := by
        rw [← mul_pow]; simp
      rw [h1, hqs, mul_right_comm, h2, one_mul]
    have ht1_eq : t₁.val = (t₀.val + k * s.val) % (4 * k) := by
      have hIs : (I : ℂ) ^ s.val = root (4 * k) ((k * s.val : ℕ) : ℤ) := by
        rw [← root_quarter, root_pow, one_mul, show 4 * k = k * 4 by ring1,
          ← root_mul_left (by omega : k ≠ 0) 4 (s.val : ℤ)]; push_cast; rfl
      have hr : root (4 * k) (t₁.val : ℤ) = root (4 * k) (((t₀.val + k * s.val : ℕ) : ℤ)) := by
        change u₁ = _; rw [hu1_eq, hIs]; dsimp [u]; rw [← root_add]
      obtain ⟨m, hm⟩ := (root_eq_iff (by omega) _ _).mp hr
      have hmod : (t₁.val : ℤ) % (4 * k) = ((t₀.val + k * s.val : ℕ) : ℤ) % (4 * k) := by
        rw [show (t₁.val : ℤ) = ((t₀.val + k * s.val : ℕ) : ℤ) + m * (4 * (k : ℤ)) by
          push_cast at hm ⊢; linarith, add_mul_emod_self_right]
      rw [Int.emod_eq_of_lt (by omega) (by have := t₁.isLt; omega)] at hmod
      exact_mod_cast hmod
    have hpair_eq : ∀ {x₁ x₂ y₁ y₂ : ℝ}, x₁ < x₂ → y₁ < y₂ →
        (x₁ = y₂ ∨ x₁ = y₁) → (x₂ = y₂ ∨ x₂ = y₁) → x₁ = y₁ ∧ x₂ = y₂ :=
      fun hlt1 hlt2 h1 h2 => by rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;>
        exact ⟨by linarith, by linarith⟩
    have hh_eq : ∀ j : Fin 4, h₁ j = h (j + s) := by
      have r00 := hm_all (h 0) (h 1) (Or.inl rfl) (Or.inl rfl)
      have r01 := hm_all (h 0) (-h 3) (Or.inl rfl) (Or.inr rfl)
      have r10 := hm_all (-h 2) (h 1) (Or.inr rfl) (Or.inl rfl)
      have i00 := hm_im (h 0) (h 1) (Or.inl rfl) (Or.inl rfl)
      have i01 := hm_im (h 0) (-h 3) (Or.inl rfl) (Or.inr rfl)
      have i10 := hm_im (-h 2) (h 1) (Or.inr rfl) (Or.inl rfl)
      rw [hqs] at r00 r01 r10 i00 i01 i10
      fin_cases s <;> simp only [Fin.isValue, pow_zero, pow_succ, Complex.one_re,
        Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.mul_re, Complex.mul_im, mul_one, mul_zero, mul_neg, sub_zero, add_zero,
        zero_add, zero_sub, neg_neg, neg_zero] at r00 r01 r10 i00 i01 i10
      · have ⟨e2, e0⟩ := hpair_eq h12 h₁02 r10 r00
        have ⟨e3, e1⟩ := hpair_eq h13 h₁13 i01 i00
        intro j; fin_cases j <;> simp <;> linarith
      · have ⟨e3, e1⟩ := hpair_eq h13 h₁02 r01 r00
        have ⟨e0, e2⟩ := hpair_eq (by linarith : -h 0 < h 2) h₁13 i00 i10
        intro j; fin_cases j <;> simp <;> linarith
      · have ⟨e0, e2⟩ := hpair_eq (by linarith : -h 0 < h 2) h₁02 r00 r10
        have ⟨e1, e3⟩ := hpair_eq (by linarith : -h 1 < h 3) h₁13 i00 i01
        intro j; fin_cases j <;> simp <;> linarith
      · have ⟨e1, e3⟩ := hpair_eq (by linarith : -h 1 < h 3) h₁02 r00 r01
        have ⟨e2, e0⟩ := hpair_eq h12 h₁13 i10 i00
        intro j; fin_cases j <;> simp <;> linarith
    refine ⟨s, ht1_eq, fun j => cos_pi_div_inj (m := 2 * k) (by omega)
      (hd₁.1 j).2.le (hd.1 (j + s)).2.le ?_⟩
    simpa only [h2kc] using hh_eq j
  · rintro ⟨s, ht1, hd1⟩
    have hu1 : u₁ = u * I ^ s.val := by
      dsimp [u₁, u]; rw [ht1]
      have hmod : root (4 * k) (((t₀.val + k * s.val) % (4 * k) : ℕ) : ℤ) =
          root (4 * k) (((t₀.val + k * s.val : ℕ) : ℤ)) :=
        (root_eq_iff (by omega) _ _).mpr ⟨-((t₀.val + k * s.val) / (4 * k) : ℕ), by
          have h : ((t₀.val + k * s.val) % (4 * k) +
            4 * k * ((t₀.val + k * s.val) / (4 * k)) : ℤ) =
            ((t₀.val + k * s.val : ℕ) : ℤ) := by
            exact_mod_cast mod_add_div (t₀.val + k * s.val) (4 * k)
          push_cast at h ⊢; linarith⟩
      rw [hmod, Nat.cast_add, root_add]; congr 1
      rw [← root_quarter, root_pow, one_mul, show 4 * k = k * 4 by ring1,
        ← root_mul_left (by omega : k ≠ 0) 4 (s.val : ℤ)]; push_cast; rfl
    have hh1 : ∀ j : Fin 4, h₁ j = h (j + s) := fun j => by simp only [h₁, h, hd1 j]
    ext z; rw [hmem_P, hmem₁, hu1, map_mul, ← mul_assoc]
    have hcs : ∀ w : ℂ, (w * cJ (I ^ s.val)).re =
        (match s.val with | 0 => w.re | 1 => w.im | 2 => -w.re | _ => -w.im) ∧
        (w * cJ (I ^ s.val)).im =
        (match s.val with | 0 => w.im | 1 => -w.re | 2 => -w.im | _ => w.re) := fun w => by
      fin_cases s <;> simp [pow_succ, Complex.mul_re, Complex.mul_im]
    simp only [(hcs (z * cJ u)).1, (hcs (z * cJ u)).2, hh1]
    fin_cases s
    · exact Iff.rfl
    · dsimp only
      change (_ ∧ _) ↔ ((_ = h 1 ∨ _ = -h 3) ∧ (-_ = h 2 ∨ -_ = -h 0))
      exact ⟨fun ⟨p, q⟩ => ⟨q, p.elim (fun e => Or.inr (by linarith))
          (fun e => Or.inl (by linarith))⟩,
        fun ⟨q, p⟩ => ⟨p.elim (fun e => Or.inr (by linarith))
          (fun e => Or.inl (by linarith)), q⟩⟩
    · dsimp only
      change (_ ∧ _) ↔ ((-_ = h 2 ∨ -_ = -h 0) ∧ (-_ = h 3 ∨ -_ = -h 1))
      exact ⟨fun ⟨p, q⟩ => ⟨p.elim (fun e => Or.inr (by linarith))
          (fun e => Or.inl (by linarith)),
          q.elim (fun e => Or.inr (by linarith)) (fun e => Or.inl (by linarith))⟩,
        fun ⟨p, q⟩ => ⟨p.elim (fun e => Or.inr (by linarith)) (fun e => Or.inl (by linarith)),
          q.elim (fun e => Or.inr (by linarith)) (fun e => Or.inl (by linarith))⟩⟩
    · dsimp only
      change (_ ∧ _) ↔ ((-_ = h 3 ∨ -_ = -h 1) ∧ (_ = h 0 ∨ _ = -h 2))
      exact ⟨fun ⟨p, q⟩ => ⟨q.elim (fun e => Or.inr (by linarith))
          (fun e => Or.inl (by linarith)), p⟩,
        fun ⟨q, p⟩ => ⟨p, q.elim (fun e => Or.inr (by linarith))
          (fun e => Or.inl (by linarith))⟩⟩

private lemma rectFromTuple_props {k : ℕ} (hk : 1 ≤ k) (t₀ : Fin (4 * k)) {d : Fin 4 → ℕ}
    (hd : IsRectSupportTuple k t₀.val d) :
    IsExtendedRectangle (2 * k) (rectFromTuple k t₀ d) ∧
    (IsBoundedRectangle (2 * k) (rectFromTuple k t₀ d) ↔ InRectDisk k d) ∧
    (IsExtendedSquare (2 * k) (rectFromTuple k t₀ d) ↔
      cos (rp * (d 0 : ℝ) / (2 * (k : ℝ))) + cos (rp * (d 2 : ℝ) / (2 * (k : ℝ))) =
        cos (rp * (d 1 : ℝ) / (2 * (k : ℝ))) + cos (rp * (d 3 : ℝ) / (2 * (k : ℝ)))) ∧
    ((∀ z ∈ rectFromTuple k t₀ d, -z ∈ rectFromTuple k t₀ d) ↔ d 0 = d 2 ∧ d 1 = d 3) ∧
    ((∃ r : Fin (2 * k), ∀ z ∈ rectFromTuple k t₀ d,
        root (2 * k) (r.val : ℤ) * cJ z ∈ rectFromTuple k t₀ d) ↔
      (d 0 = d 2 ∨ d 1 = d 3 ∨ (d 0 = d 1 ∧ d 2 = d 3) ∨ (d 0 = d 3 ∧ d 2 = d 1))) ∧
    (∀ (t₁ : Fin (4 * k)) (d₁ : Fin 4 → ℕ), IsRectSupportTuple k t₁.val d₁ →
      (rectFromTuple k t₀ d = rectFromTuple k t₁ d₁ ↔
        ∃ s : Fin 4, t₁.val = (t₀.val + k * s.val) % (4 * k) ∧
          ∀ j : Fin 4, d₁ j = d (j + s))) := by
  let h : Fin 4 → ℝ := fun j => cos (rp * (d j : ℝ) / (2 * (k : ℝ)))
  let u : ℂ := root (4 * k) (t₀.val : ℤ)
  have h2kc : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring1
  have ha : 0 < (h 0 + h 2) / 2 := by
    have := (cos_add_pos_iff (m := 2 * k) (by omega) (hd.1 0).2.le (hd.1 2).2.le).mpr hd.2.2.2.2.2.1
    dsimp [h]; rw [← h2kc]; linarith
  have hb : 0 < (h 1 + h 3) / 2 := by
    have := (cos_add_pos_iff (m := 2 * k) (by omega) (hd.1 1).2.le (hd.1 3).2.le).mpr hd.2.2.2.2.2.2
    dsimp [h]; rw [← h2kc]; linarith
  set a := (h 0 + h 2) / 2
  set b := (h 1 + h 3) / 2
  set c : ℂ := u * ((((h 0 - h 2) / 2 : ℝ) : ℂ) + (((h 1 - h 3) / 2 : ℝ) : ℂ) * I)
  let v : ℕ → ℂ := fun r =>
    u * ((if r = 0 ∨ r = 1 then (h 0 : ℂ) else -(h 2 : ℂ)) +
      (if r = 1 ∨ r = 2 then (h 1 : ℂ) else -(h 3 : ℂ)) * I)
  have hv_std : ∀ r : ℕ, c + u * ((if r = 0 ∨ r = 1 then (a : ℂ) else -(a : ℂ)) +
      (if r = 1 ∨ r = 2 then (b : ℂ) else -(b : ℂ)) * I) = v r := fun r => by
    dsimp [c, v, a, b]; push_cast; split_ifs <;> ring1
  have hucu : u * cJ u = 1 := by rw [mul_conj, Complex.normSq_eq_norm_sq, root_norm]; simp
  have hv_norm : ∀ (r : ℕ) (hr : r ∈ range 4), ‖v r‖ ^ 2 = h ⟨r, mem_range.mp hr⟩ ^ 2 +
      h ⟨(r + 3) % 4, mod_lt _ (by norm_num)⟩ ^ 2 := fun r hr => by
    have hr4 := mem_range.mp hr
    dsimp only [v]; rw [norm_mul, root_norm, one_mul, Complex.sq_norm, normSq_apply]
    interval_cases r <;> simp [sq] <;> ring1
  have hchord : ∀ j : Fin 4, ∃ i₁ i₂ : Fin (2 * k), i₁ ≠ i₂ ∧
      segment ℝ (v j.val) (v ((j.val + 1) % 4)) ⊆ regularNGonLine (2 * k) i₁ i₂ ∧
      (‖v j.val‖ ≤ 1 → ‖v ((j.val + 1) % 4)‖ ≤ 1 →
        segment ℝ (v j.val) (v ((j.val + 1) % 4)) ⊆
          segment ℝ (regularNGonVertex (2 * k) i₁) (regularNGonVertex (2 * k) i₂)) := fun j => by
    set tj := t₀.val + k * j.val
    have hpar : d j % 2 = tj % 2 := by
      have := hd.2.1; have := hd.2.2.1; have := hd.2.2.2.1; have := hd.2.2.2.2.1
      dsimp [tj]; fin_cases j <;> dsimp <;> omega
    have ⟨hij, hline, hseg⟩ := chord_support_core (m := 2 * k) (by omega) tj (d j)
      (hd.1 j).1 (hd.1 j).2 hpar
    have hrw : root (2 * (2 * k)) (tj : ℤ) = u * I ^ j.val := by
      have htj : (tj : ℤ) = (t₀.val : ℤ) + ((k * j.val : ℕ) : ℤ) := by
        exact Nat.cast_add t₀.val (k * j.val)
      rw [show 2 * (2 * k) = 4 * k by ring1, htj, root_add]
      congr 1; rw [← root_quarter, root_pow, one_mul, show 4 * k = k * 4 by ring1,
        ← root_mul_left (by omega : k ≠ 0) 4 (j.val : ℤ)]; push_cast; rfl
    have hre_v : ∀ r : ℕ, r = j.val ∨ r = (j.val + 1) % 4 →
        (v r * cJ (u * I ^ j.val)).re = h j := fun r hrc => by
      have hmul : ∀ x y : ℝ, (u * ((x : ℂ) + (y : ℂ) * I) * cJ (u * I ^ j.val)).re =
          (if j.val = 0 then x else if j.val = 1 then y else if j.val = 2 then -x else -y) :=
        fun x y => by
          rw [map_mul, show u * ((x : ℂ) + (y : ℂ) * I) * (cJ u * cJ (I ^ j.val)) =
            (u * cJ u) * (((x : ℂ) + (y : ℂ) * I) * cJ (I ^ j.val)) by ring1, hucu, one_mul]
          fin_cases j <;> simp [pow_succ]
      rcases hrc with rfl | rfl
      · fin_cases j
        · have e := hmul (h 0) (-h 3)
          rw [Complex.ofReal_neg] at e; dsimp only [v]; simpa using e
        · dsimp only [v]; simpa using hmul (h 0) (h 1)
        · have e := hmul (-h 2) (h 1)
          rw [Complex.ofReal_neg, neg_neg] at e; dsimp only [v]; simpa using e
        · have e := hmul (-h 2) (-h 3)
          rw [Complex.ofReal_neg, Complex.ofReal_neg, neg_neg] at e
          dsimp only [v]; simpa using e
      · fin_cases j
        · dsimp only [v]; simpa using hmul (h 0) (h 1)
        · have e := hmul (-h 2) (h 1)
          rw [Complex.ofReal_neg] at e; dsimp only [v]; simpa using e
        · have e := hmul (-h 2) (-h 3)
          rw [Complex.ofReal_neg, Complex.ofReal_neg, neg_neg] at e
          dsimp only [v]; simpa using e
        · have e := hmul (h 0) (-h 3)
          rw [Complex.ofReal_neg, neg_neg] at e; dsimp only [v]; simpa using e
    have ⟨hl, hs⟩ := seg_sub_halfline (hre_v j.val (Or.inl rfl))
      (hre_v ((j.val + 1) % 4) (Or.inr rfl))
    exact ⟨_, _, hij, by rw [hline, hrw, h2kc]; exact hl,
      fun h1 h2 => by rw [hseg, hrw, h2kc]; exact hs h1 h2⟩
  have hext : IsExtendedRectangle (2 * k) (rectFromTuple k t₀ d) :=
    ⟨c, u, a, b, ha, hb, root_norm _ _, by
        simp only [rectFromTuple, coe_image, hv_std]; rfl,
      fun r hr => by
        simp only [hv_std]
        obtain ⟨i₁, i₂, hij, hl, _⟩ := hchord ⟨r, mem_range.mp hr⟩
        exact ⟨i₁, i₂, hij, hl⟩⟩
  have hmem_P : ∀ z : ℂ, z ∈ rectFromTuple k t₀ d ↔
      ((z * cJ u).re = h 0 ∨ (z * cJ u).re = -h 2) ∧
      ((z * cJ u).im = h 1 ∨ (z * cJ u).im = -h 3) := fun z => by
    have hcoord : ∀ x y : ℝ, (u * ((x : ℂ) + (y : ℂ) * I) * cJ u).re = x ∧
        (u * ((x : ℂ) + (y : ℂ) * I) * cJ u).im = y := fun x y => by
      rw [show u * ((x : ℂ) + (y : ℂ) * I) * cJ u = (u * cJ u) * ((x : ℂ) + (y : ℂ) * I) by ring1,
        hucu, one_mul]; simp
    simp only [rectFromTuple, mem_image, mem_range]
    refine ⟨?_, fun ⟨hx, hy⟩ => ?_⟩
    · rintro ⟨r, hr, rfl⟩
      interval_cases r
      · have e := hcoord (h 0) (-h 3); rw [Complex.ofReal_neg] at e
        dsimp only [u, h] at e; simpa using And.intro (Or.inl e.1) (Or.inr e.2)
      · have e := hcoord (h 0) (h 1)
        dsimp only [u, h] at e; simpa using And.intro (Or.inl e.1) (Or.inl e.2)
      · have e := hcoord (-h 2) (h 1); rw [Complex.ofReal_neg] at e
        dsimp only [u, h] at e; simpa using And.intro (Or.inr e.1) (Or.inl e.2)
      · have e := hcoord (-h 2) (-h 3); rw [Complex.ofReal_neg, Complex.ofReal_neg] at e
        dsimp only [u, h] at e; simpa using And.intro (Or.inr e.1) (Or.inr e.2)
    · have hrec : ∀ x y : ℝ, (z * cJ u).re = x → (z * cJ u).im = y →
          u * ((x : ℂ) + (y : ℂ) * I) = z := fun x y ex ey => by
        have : z * cJ u = (x : ℂ) + (y : ℂ) * I := Complex.ext (by simp [ex]) (by simp [ey])
        rw [← this]; calc u * (z * cJ u) = z * (u * cJ u) := by ring1
          _ = z := by rw [hucu, mul_one]
      rcases hx with ex | ex <;> rcases hy with ey | ey
      · refine ⟨1, by norm_num, ?_⟩
        have e := hrec (h 0) (h 1) ex ey; dsimp only [u, h] at e; simpa using e
      · refine ⟨0, by norm_num, ?_⟩
        have e := hrec (h 0) (-h 3) ex ey
        rw [Complex.ofReal_neg] at e; dsimp only [u, h] at e; simpa using e
      · refine ⟨2, by norm_num, ?_⟩
        have e := hrec (-h 2) (h 1) ex ey
        rw [Complex.ofReal_neg] at e; dsimp only [u, h] at e; simpa using e
      · refine ⟨3, by norm_num, ?_⟩
        have e := hrec (-h 2) (-h 3) ex ey
        rw [Complex.ofReal_neg, Complex.ofReal_neg] at e; dsimp only [u, h] at e; simpa using e
  have h12 : -h 2 < h 0 := by have : 0 < a := ha; dsimp [a] at this; linarith
  have h13 : -h 3 < h 1 := by have : 0 < b := hb; dsimp [b] at this; linarith
  have huniq := rectFromTuple_eq_iff hk t₀ d hd h12 h13 hmem_P
  have hinj_h : ∀ i j : Fin 4, h i = h j → d i = d j := fun i j hij =>
    cos_pi_div_inj (m := 2 * k) (by omega) (hd.1 i).2.le (hd.1 j).2.le (by simpa [h2kc] using hij)
  refine ⟨hext, ?_, ?_, ?_, ?_, huniq⟩
  · refine ⟨fun ⟨c', u', a', b', ha', hb', hu', hP', he'⟩ => ?_, fun hdisk => ?_⟩
    · have hnorm_all : ∀ z ∈ rectFromTuple k t₀ d, ‖z‖ ≤ 1 := fun z hz => by
        have hz' : z ∈ (rectFromTuple k t₀ d : Set ℂ) := hz
        rw [hP'] at hz'; obtain ⟨r, hr, rfl⟩ := hz'
        obtain ⟨i₁, i₂, hij, hs⟩ := he' r hr
        obtain ⟨_, _, _, _, _, _, _, hseg⟩ := chord_to_support hij
        exact (hseg ▸ hs (left_mem_segment ℝ _ _)).2
      intro j
      have hjv : v ((j.val + 1) % 4) ∈ rectFromTuple k t₀ d :=
        mem_image.mpr ⟨(j.val + 1) % 4, mem_range.mpr (mod_lt _ (by norm_num)), rfl⟩
      have hn1 := (sq_le_one_iff₀ (norm_nonneg _)).mpr (hnorm_all _ hjv)
      rw [hv_norm ((j.val + 1) % 4) (mem_range.mpr (mod_lt _ (by norm_num)))] at hn1
      refine (cos_sq_sum_le_one_iff hk (hd.1 j).2.le (hd.1 (j + 1)).2.le).mp ?_
      fin_cases j <;> (dsimp [h] at hn1 ⊢; linarith)
    · have hvn : ∀ r ∈ range 4, ‖v r‖ ≤ 1 := fun r hr => by
        refine (sq_le_one_iff₀ (norm_nonneg _)).mp ?_
        rw [hv_norm r hr]
        have hr4 := mem_range.mp hr
        interval_cases r
        · have := (cos_sq_sum_le_one_iff hk (hd.1 3).2.le (hd.1 0).2.le).mpr (hdisk 3)
          dsimp [h]; linarith
        · have := (cos_sq_sum_le_one_iff hk (hd.1 0).2.le (hd.1 1).2.le).mpr (hdisk 0)
          dsimp [h]; linarith
        · have := (cos_sq_sum_le_one_iff hk (hd.1 1).2.le (hd.1 2).2.le).mpr (hdisk 1)
          dsimp [h]; linarith
        · have := (cos_sq_sum_le_one_iff hk (hd.1 2).2.le (hd.1 3).2.le).mpr (hdisk 2)
          dsimp [h]; linarith
      refine ⟨c, u, a, b, ha, hb, root_norm _ _,
        by simp only [rectFromTuple, coe_image, hv_std]; rfl, fun r hr => ?_⟩
      simp only [hv_std]
      obtain ⟨i₁, i₂, hij, _, hs⟩ := hchord ⟨r, mem_range.mp hr⟩
      exact ⟨i₁, i₂, hij,
        hs (hvn r hr) (hvn ((r + 1) % 4) (mem_range.mpr (mod_lt _ (by norm_num))))⟩
  · rw [(square_iff_eq_rect (2 * k) _).2]
    refine ⟨fun ⟨c', u', a', ha', hu', hP', he'⟩ => ?_, fun hseq => ?_⟩
    · obtain ⟨k', _, hkk, t₁, d₁, hd₁, hu1', h2a', h2b', hc1'⟩ :=
        rect_to_support_data ha' ha' hu' he'
      have hke : k = k' := by omega
      subst hke
      have hPeq : rectFromTuple k t₀ d = rectFromTuple k t₁ d₁ := by
        apply Finset.coe_injective; rw [hP', rectFromTuple, coe_image]
        set b' : ℝ := a'
        have h2a1 : a' = (cos (rp * (d₁ 0 : ℝ) / (2 * (k : ℝ))) +
            cos (rp * (d₁ 2 : ℝ) / (2 * (k : ℝ)))) / 2 := by linarith
        have h2b1 : b' = (cos (rp * (d₁ 1 : ℝ) / (2 * (k : ℝ))) +
            cos (rp * (d₁ 3 : ℝ) / (2 * (k : ℝ)))) / 2 := by dsimp [b']; linarith
        refine Set.image_congr fun r _ => ?_
        dsimp only
        change c' + u' * ((if r = 0 ∨ r = 1 then (a' : ℂ) else -(a' : ℂ)) +
          (if r = 1 ∨ r = 2 then (b' : ℂ) else -(b' : ℂ)) * I) = _
        rw [hc1', hu1', h2a1, h2b1]
        simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_ofNat]
        split_ifs <;> ring1
      obtain ⟨s, _, hds⟩ := (huniq t₁ d₁ hd₁).mp hPeq
      have heq1 : cos (rp * (d₁ 0 : ℝ) / (2 * (k : ℝ))) +
          cos (rp * (d₁ 2 : ℝ) / (2 * (k : ℝ))) =
          cos (rp * (d₁ 1 : ℝ) / (2 * (k : ℝ))) +
          cos (rp * (d₁ 3 : ℝ) / (2 * (k : ℝ))) := by linarith
      simp only [hds] at heq1
      fin_cases s
      · change cos (rp * (d 0 : ℝ) / _) + cos (rp * (d 2 : ℝ) / _) =
          cos (rp * (d 1 : ℝ) / _) + cos (rp * (d 3 : ℝ) / _) at heq1; linarith
      · change cos (rp * (d 1 : ℝ) / _) + cos (rp * (d 3 : ℝ) / _) =
          cos (rp * (d 2 : ℝ) / _) + cos (rp * (d 0 : ℝ) / _) at heq1; linarith
      · change cos (rp * (d 2 : ℝ) / _) + cos (rp * (d 0 : ℝ) / _) =
          cos (rp * (d 3 : ℝ) / _) + cos (rp * (d 1 : ℝ) / _) at heq1; linarith
      · change cos (rp * (d 3 : ℝ) / _) + cos (rp * (d 1 : ℝ) / _) =
          cos (rp * (d 0 : ℝ) / _) + cos (rp * (d 2 : ℝ) / _) at heq1; linarith
    · have hab : b = a := by dsimp [a, b, h]; linarith
      refine ⟨c, u, a, ha, root_norm _ _, ?_, fun r hr => ?_⟩
      · rw [rectFromTuple, coe_image]
        exact Set.image_congr fun r _ => by
          have e := (hv_std r).symm; rw [hab] at e; exact e
      · obtain ⟨i₁, i₂, hij, hl, _⟩ := hchord ⟨r, mem_range.mp hr⟩
        have e1 := (hv_std r).symm; have e2 := (hv_std ((r + 1) % 4)).symm
        rw [hab] at e1 e2; rw [e1, e2] at hl
        exact ⟨i₁, i₂, hij, hl⟩
  · have hneg_eq : (rectFromTuple k t₀ d).image (fun z => -z) =
        rectFromTuple k ⟨(t₀.val + 2 * k) % (4 * k), mod_lt _ (by omega)⟩ d := by
      have hu2 : root (4 * k) (((t₀.val + 2 * k) % (4 * k) : ℕ) : ℤ) = -u :=
        (neg_root_four_mul k t₀.val (by omega)).symm
      ext z; simp only [rectFromTuple, mem_image, mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        exact ⟨r, hr, by rw [hu2]; dsimp only [u]; ring1⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨_, ⟨r, hr, rfl⟩, by rw [hu2]; dsimp only [u]; ring1⟩
    have hd_neg : IsRectSupportTuple k ((t₀.val + 2 * k) % (4 * k)) d := by
      have hm2 : ((t₀.val + 2 * k) % (4 * k)) % 2 = t₀.val % 2 := by
        rw [Nat.mod_mod_of_dvd _ ⟨2 * k, by ring1⟩]; omega
      exact ⟨hd.1, hd.2.1.trans hm2.symm, hd.2.2.1.trans hm2.symm,
        by have := hd.2.2.2.1; omega, by have := hd.2.2.2.2.1; omega,
        hd.2.2.2.2.2.1, hd.2.2.2.2.2.2⟩
    have hclosed_iff : (∀ z ∈ rectFromTuple k t₀ d, -z ∈ rectFromTuple k t₀ d) ↔
        rectFromTuple k t₀ d = (rectFromTuple k t₀ d).image (fun z => -z) :=
      ⟨fun hc => (eq_of_subset_of_card_le (image_subset_iff.mpr hc)
        (by rw [card_image_of_injective _ neg_injective])).symm,
       fun he z hz => by rw [he]; exact mem_image_of_mem _ hz⟩
    rw [hclosed_iff, hneg_eq, huniq _ d hd_neg]
    refine ⟨fun ⟨s, hts, hds⟩ => ?_, fun ⟨e0, e1⟩ =>
      ⟨2, by dsimp; rw [mul_comm k 2], fun j => by fin_cases j <;> simp [e0, e1]⟩⟩
    have hs2 : s = 2 := by
      have hm4 : ∀ x < 8 * k, x % (4 * k) = if x < 4 * k then x else x - 4 * k := fun x hx => by
        split_ifs with h
        · exact mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega)]; exact mod_eq_of_lt (by omega)
      have := t₀.isLt
      fin_cases s <;> dsimp at hts <;>
        first | rfl | (rw [hm4 _ (by omega), hm4 _ (by omega)] at hts; split_ifs at hts <;> omega)
    subst hs2; exact ⟨hds 0, hds 1⟩
  · have hrefl_img : ∀ r : Fin (2 * k),
        (rectFromTuple k t₀ d).image (fun z => root (2 * k) (r.val : ℤ) * cJ z) =
          rectFromTuple k ⟨(2 * r.val + 4 * k - t₀.val) % (4 * k), mod_lt _ (by omega)⟩
            (quad (d 0) (d 3) (d 2) (d 1)) := fun r => by
      set t₁ : Fin (4 * k) := ⟨(2 * r.val + 4 * k - t₀.val) % (4 * k), mod_lt _ (by omega)⟩
      have hu1 : root (4 * k) (t₁.val : ℤ) = root (2 * k) (r.val : ℤ) * cJ u := by
        dsimp [u, t₁]; rw [root_conj, show root (2 * k) (r.val : ℤ) = root (4 * k) (2 * r.val) by
          rw [show 4 * k = 2 * (2 * k) by ring1]
          simpa using (root_mul_left (by norm_num : (2 : ℕ) ≠ 0) (2 * k) (r.val : ℤ)).symm,
          ← root_add]
        refine (root_eq_iff (by omega) _ _).mpr
          ⟨-((2 * r.val + 4 * k - t₀.val) / (4 * k) : ℕ) + 1,
          by
            set M := 2 * r.val + 4 * k - t₀.val
            have h : (((M % (4 * k) : ℕ) : ℤ) + ((4 * k : ℕ) : ℤ) * (((M / (4 * k) : ℕ) : ℤ))) =
              (M : ℤ) := by exact_mod_cast mod_add_div M (4 * k)
            have hM : (M : ℤ) = 2 * (r.val : ℤ) + 4 * (k : ℤ) - (t₀.val : ℤ) := by
              have := t₀.isLt; dsimp only [M]; omega
            rw [hM] at h; push_cast at h ⊢; linarith⟩
      ext z; simp only [rectFromTuple, mem_image, mem_range]
      have hmap : ∀ m ∈ range 4,
          root (2 * k) (r.val : ℤ) * cJ (v m) =
            root (4 * k) (t₁.val : ℤ) *
              ((if (5 - m) % 4 = 0 ∨ (5 - m) % 4 = 1 then (h 0 : ℂ) else -(h 2 : ℂ)) +
               (if (5 - m) % 4 = 1 ∨ (5 - m) % 4 = 2 then (h 3 : ℂ) else -(h 1 : ℂ)) * I) := by
        intro m hm; have hm4 := mem_range.mp hm
        rw [hu1]; dsimp [v]
        interval_cases m <;> simp [map_mul, map_add, conj_ofReal, Complex.conj_I] <;> ring1
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
        refine ⟨(5 - m) % 4, mod_lt _ (by norm_num), ?_⟩
        simp only [quad_0, quad_1, quad_2, quad_3]
        exact (hmap m (mem_range.mpr hm)).symm
      · rintro ⟨m, hm, rfl⟩
        refine ⟨_, ⟨(5 - m) % 4, mod_lt _ (by norm_num), rfl⟩, ?_⟩
        have e := hmap ((5 - m) % 4) (mem_range.mpr (mod_lt _ (by norm_num)))
        rw [show (5 - (5 - m) % 4) % 4 = m by omega] at e
        simp only [quad_0, quad_1, quad_2, quad_3]; exact e
    have hrefl_supp : ∀ r : Fin (2 * k),
        IsRectSupportTuple k ((2 * r.val + 4 * k - t₀.val) % (4 * k))
          (quad (d 0) (d 3) (d 2) (d 1)) := fun r => by
      have hm2 : ((2 * r.val + 4 * k - t₀.val) % (4 * k)) % 2 = t₀.val % 2 := by
        rw [Nat.mod_mod_of_dvd _ ⟨2 * k, by ring1⟩]; have := t₀.isLt; omega
      have := hd.2.1; have := hd.2.2.1; have := hd.2.2.2.1; have := hd.2.2.2.2.1
      have := hd.2.2.2.2.2
      exact ⟨fun j => by fin_cases j <;> simp [quad, hd.1],
        by simp [quad]; omega, by simp [quad]; omega, by simp [quad]; omega,
        by simp [quad]; omega, by simp [quad]; omega, by simp [quad]; omega⟩
    have hrefl_inj : ∀ r : Fin (2 * k),
        Injective (fun z : ℂ => root (2 * k) (r.val : ℤ) * cJ z) := fun r x y hxy =>
      cJ.injective (mul_left_cancel₀ (root_ne_zero _ _) hxy)
    have hcl : ∀ r : Fin (2 * k),
        (∀ z ∈ rectFromTuple k t₀ d, root (2 * k) (r.val : ℤ) * cJ z ∈ rectFromTuple k t₀ d) ↔
        rectFromTuple k t₀ d =
          (rectFromTuple k t₀ d).image (fun z => root (2 * k) (r.val : ℤ) * cJ z) := fun r =>
      ⟨fun hc => (eq_of_subset_of_card_le (image_subset_iff.mpr hc)
        (by rw [card_image_of_injective _ (hrefl_inj r)])).symm,
       fun he z hz => by rw [he]; exact mem_image_of_mem _ hz⟩
    simp only [hcl, hrefl_img]
    refine ⟨fun ⟨r, hr⟩ => ?_, fun hsym => ?_⟩
    · obtain ⟨s, _, hds⟩ := (huniq _ _ (hrefl_supp r)).mp hr
      fin_cases s
      · exact Or.inr (Or.inl (hds 1).symm)
      · exact Or.inr (Or.inr (Or.inl ⟨hds 0, (hds 1).symm⟩))
      · exact Or.inl (hds 0)
      · exact Or.inr (Or.inr (Or.inr ⟨hds 0, hds 2⟩))
    · have hmk : ∀ (s : Fin 4), 2 ∣ k * s.val →
          (∀ j : Fin 4, quad (d 0) (d 3) (d 2) (d 1) j = d (j + s)) →
          ∃ r : Fin (2 * k), (2 * r.val + 4 * k - t₀.val) % (4 * k) =
            (t₀.val + k * s.val) % (4 * k) ∧
            ∀ j : Fin 4, quad (d 0) (d 3) (d 2) (d 1) j = d (j + s) := fun s ⟨q, hq⟩ hds => by
        refine ⟨⟨(t₀.val + q) % (2 * k), mod_lt _ (by omega)⟩, ?_, hds⟩
        have hd : (((t₀.val + q) % (2 * k) : ℕ) : ℤ) +
            ((2 * k : ℕ) : ℤ) * (((t₀.val + q) / (2 * k) : ℕ) : ℤ) =
            ((t₀.val + q : ℕ) : ℤ) := by exact_mod_cast mod_add_div (t₀.val + q) (2 * k)
        have hqz : ((k * s.val : ℕ) : ℤ) = ((2 * q : ℕ) : ℤ) := by exact_mod_cast hq
        have h1 : 2 * ((t₀.val + q) % (2 * k)) + 4 * k - t₀.val +
            4 * k * ((t₀.val + q) / (2 * k)) = t₀.val + k * s.val + 4 * k := by
          have hle : t₀.val ≤ 2 * ((t₀.val + q) % (2 * k)) + 4 * k :=
            le_trans t₀.isLt.le (Nat.le_add_left _ _)
          zify [hle]; push_cast at hd hqz ⊢; linarith
        have hm := congr_arg (· % (4 * k)) h1
        rwa [Nat.add_mul_mod_self_left, Nat.add_mod_right] at hm
      have hke_of_eq : ∀ i j : Fin 4, i.val % 2 = 0 → j.val % 2 = 1 → d i = d j → 2 ∣ k :=
        fun i j hi hj hij => by
          have ei : d i % 2 = t₀.val % 2 := by
            fin_cases i <;> first | exact hd.2.1 | exact hd.2.2.1 | contradiction
          have ej : d j % 2 = (t₀.val + k) % 2 := by
            fin_cases j <;> first | exact hd.2.2.2.1 | exact hd.2.2.2.2.1 | contradiction
          rw [hij] at ei; exact Nat.dvd_of_mod_eq_zero (by omega)
      rcases hsym with e02 | e13 | ⟨e01, e23⟩ | ⟨e03, e21⟩
      · obtain ⟨r, htr, hds⟩ := hmk 2 ⟨k, mul_comm k 2⟩
          (fun j => by fin_cases j <;> simp [quad, e02])
        exact ⟨r, (huniq _ _ (hrefl_supp r)).mpr ⟨2, htr, hds⟩⟩
      · obtain ⟨r, htr, hds⟩ := hmk 0 ⟨0, by simp⟩ (fun j => by fin_cases j <;> simp [quad, e13])
        exact ⟨r, (huniq _ _ (hrefl_supp r)).mpr ⟨0, htr, hds⟩⟩
      · obtain ⟨q, hq⟩ := hke_of_eq 0 1 rfl rfl e01
        obtain ⟨r, htr, hds⟩ := hmk 1 ⟨q, by simpa using hq⟩
          (fun j => by fin_cases j <;> simp [quad, e01, e23])
        exact ⟨r, (huniq _ _ (hrefl_supp r)).mpr ⟨1, htr, hds⟩⟩
      · obtain ⟨q, hq⟩ := hke_of_eq 0 3 rfl rfl e03
        obtain ⟨r, htr, hds⟩ := hmk 3 ⟨3 * q, by dsimp; linarith⟩
          (fun j => by fin_cases j <;> simp [quad, e03, e21])
        exact ⟨r, (huniq _ _ (hrefl_supp r)).mpr ⟨3, htr, hds⟩⟩

private lemma four_to_one_rect_count {k : ℕ} (hk : 1 ≤ k)
    (Q : (Fin 4 → ℕ) → Prop)
    (hQ_shift : ∀ (d : Fin 4 → ℕ) (s : Fin 4), Q d → Q (fun j => d (j + s)))
    (S : Set (Finset ℂ))
    (hS : S = {P | ∃ (t₀ : Fin (4 * k)) (d : Fin 4 → ℕ),
      IsRectSupportTuple k t₀.val d ∧ Q d ∧ P = rectFromTuple k t₀ d}) :
    4 * S.ncard = 2 * k * ({d | IsRectSupportTuple k 0 d ∧ Q d}.ncard +
      {d | IsRectSupportTuple k 1 d ∧ Q d}.ncard) := by
  classical
  let D : Set (Fin (4 * k) × (Fin 4 → ℕ)) :=
    {p | IsRectSupportTuple k p.1.val p.2 ∧ Q p.2}
  have hDfin : D.Finite := by
    let B : Finset (Fin 4 → ℕ) := (Fintype.piFinset fun _ : Fin 4 => range (2 * k))
    refine ((univ : Finset (Fin (4 * k))) ×ˢ B).finite_toSet.subset fun ⟨t, d⟩ ⟨hr, _⟩ => ?_
    simp only [coe_product, Set.mem_prod, coe_univ, Set.mem_univ, true_and, mem_coe, B,
      Fintype.mem_piFinset, mem_range]
    exact fun j => (hr.1 j).2
  have hSfin : S.Finite := by
    rw [hS]
    refine (hDfin.image fun p => rectFromTuple k p.1 p.2).subset ?_
    rintro _ ⟨t₀, d, hr, hq, rfl⟩; exact ⟨(t₀, d), ⟨hr, hq⟩, rfl⟩
  have h4 : 4 * S.ncard = D.ncard := by
    obtain ⟨DF, hDF⟩ := hDfin.exists_finset_coe
    obtain ⟨SF, hSF⟩ := hSfin.exists_finset_coe
    rw [← hDF, ← hSF, Set.ncard_coe_finset, Set.ncard_coe_finset]
    have hmap : ∀ p ∈ DF, rectFromTuple k p.1 p.2 ∈ SF := fun ⟨t₀, d⟩ hp => by
      have hp' : (t₀, d) ∈ D := by rw [← hDF]; exact mem_coe.mpr hp
      have hs' : rectFromTuple k t₀ d ∈ S := by rw [hS]; exact ⟨t₀, d, hp'.1, hp'.2, rfl⟩
      exact mem_coe.mp (hSF.symm ▸ hs')
    have hpart : DF.card = ∑ P ∈ SF, (DF.filter (fun p => rectFromTuple k p.1 p.2 = P)).card :=
      card_eq_sum_card_fiberwise hmap
    have hfib4 : ∀ P ∈ SF, (DF.filter (fun p => rectFromTuple k p.1 p.2 = P)).card = 4 :=
      fun P hP => by
        have hPS : P ∈ S := by rw [← hSF]; exact mem_coe.mpr hP
        rw [hS] at hPS
        obtain ⟨t₀, d, hr, hq, rfl⟩ := hPS
        let act : Fin 4 → Fin (4 * k) × (Fin 4 → ℕ) := fun s =>
          (⟨(t₀.val + k * s.val) % (4 * k), mod_lt _ (by omega)⟩, fun j => d (j + s))
        have hact_eq : DF.filter (fun p => rectFromTuple k p.1 p.2 = rectFromTuple k t₀ d) =
            (univ : Finset (Fin 4)).image act := by
          ext ⟨t₁, d₁⟩; simp only [mem_filter, mem_image, mem_univ, true_and]
          refine ⟨fun ⟨hm, he⟩ => ?_, fun ⟨s, hs⟩ => ?_⟩
          · have ⟨hr₁, _⟩ : (t₁, d₁) ∈ D := by rw [← hDF]; exact mem_coe.mpr hm
            obtain ⟨s, hts, hds⟩ :=
              ((rectFromTuple_props hk t₀ hr).2.2.2.2.2 t₁ d₁ hr₁).mp he.symm
            exact ⟨s, Prod.ext (Fin.ext hts.symm) (funext fun j => (hds j).symm)⟩
          · rcases Prod.mk.inj hs with ⟨rfl, rfl⟩
            have hr₁ : IsRectSupportTuple k ((t₀.val + k * s.val) % (4 * k))
                (fun j => d (j + s)) := by
              have hm2 : ((t₀.val + k * s.val) % (4 * k)) % 2 = (t₀.val + k * s.val) % 2 :=
                Nat.mod_mod_of_dvd _ ⟨2 * k, by ring1⟩
              have p0 := hr.2.1; have p2 := hr.2.2.1; have p1 := hr.2.2.2.1
              have p3 := hr.2.2.2.2.1; have ⟨s0, s1⟩ := hr.2.2.2.2.2
              refine ⟨fun j => hr.1 (j + s), ?_, ?_, ?_, ?_, ?_, ?_⟩
              all_goals (fin_cases s <;> dsimp at hm2 ⊢ <;> omega)
            have hD1 : act s ∈ D := ⟨hr₁, hQ_shift d s hq⟩
            exact ⟨mem_coe.mp (hDF.symm ▸ hD1),
              (((rectFromTuple_props hk t₀ hr).2.2.2.2.2 _ _ hr₁).mpr
                ⟨s, rfl, fun _ => rfl⟩).symm⟩
        rw [hact_eq, card_image_of_injective]
        · simp
        · intro s₁ s₂ hs
          have ht := congr_arg (fun p => p.1.val) hs
          dsimp [act] at ht; have := t₀.isLt
          have hm4 : ∀ x < 8 * k, x % (4 * k) = if x < 4 * k then x else x - 4 * k :=
            fun x hx => by
              split_ifs with h
              · exact mod_eq_of_lt h
              · rw [Nat.mod_eq_sub_mod (by omega)]; exact mod_eq_of_lt (by omega)
          fin_cases s₁ <;> fin_cases s₂ <;> dsimp at ht <;>
            first | rfl |
              (rw [hm4 _ (by omega), hm4 _ (by omega)] at ht; split_ifs at ht <;> omega)
    rw [hpart, sum_congr rfl hfib4, sum_const, smul_eq_mul, mul_comm]
  rw [h4]
  let D0 : Set (Fin 4 → ℕ) := {d | IsRectSupportTuple k 0 d ∧ Q d}
  let D1 : Set (Fin 4 → ℕ) := {d | IsRectSupportTuple k 1 d ∧ Q d}
  let T0 : Finset (Fin (4 * k)) := univ.filter (fun t => t.val % 2 = 0)
  let T1 : Finset (Fin (4 * k)) := univ.filter (fun t => t.val % 2 = 1)
  have hTeq : D = ((T0 : Set _) ×ˢ D0) ∪ ((T1 : Set _) ×ˢ D1) := by
    ext ⟨t, d⟩; simp only [D, D0, D1, T0, T1, Set.mem_ofPred, Set.mem_union, Set.mem_prod,
      mem_coe, mem_filter, mem_univ, true_and, IsRectSupportTuple]
    by_cases ht : t.val % 2 = 0
    · have : (t.val + k) % 2 = (0 + k) % 2 := by omega
      simp [ht, this]
    · have ht1 : t.val % 2 = 1 := by omega
      have : (t.val + k) % 2 = (1 + k) % 2 := by omega
      simp [ht1, this]
  have hT0c : T0.card = 2 * k := by
    refine (card_bij (fun m hm => (⟨2 * m, by have := mem_range.mp hm; omega⟩ : Fin (4 * k)))
      (fun m hm => by simp [T0])
      (fun m1 _ m2 _ h => by have := congr_arg Fin.val h; dsimp at this; omega)
      fun t ht => ⟨t.val / 2, mem_range.mpr (by have := t.isLt; omega),
        Fin.ext (by have := (mem_filter.mp ht).2; dsimp; omega)⟩).symm.trans (card_range _)
  have hT1c : T1.card = 2 * k := by
    refine (card_bij (fun m hm => (⟨2 * m + 1, by have := mem_range.mp hm; omega⟩ : Fin (4 * k)))
      (fun m hm => by simp [T1])
      (fun m1 _ m2 _ h => by have := congr_arg Fin.val h; dsimp at this; omega)
      fun t ht => ⟨t.val / 2, mem_range.mpr (by have := t.isLt; omega),
        Fin.ext (by have := (mem_filter.mp ht).2; dsimp; omega)⟩).symm.trans (card_range _)
  have hdis : Disjoint ((T0 : Set _) ×ˢ D0) ((T1 : Set _) ×ˢ D1) :=
    Set.disjoint_left.mpr fun (p : Fin (4 * k) × (Fin 4 → ℕ)) h0 h1 => by
      have e0 := (mem_filter.mp h0.1).2; have e1 := (mem_filter.mp h1.1).2; omega
  rw [hTeq, Set.ncard_union_eq hdis (hDfin.subset (by rw [hTeq]; exact Set.subset_union_left))
      (hDfin.subset (by rw [hTeq]; exact Set.subset_union_right)),
    Set.ncard_prod, Set.ncard_prod, Set.ncard_coe_finset, Set.ncard_coe_finset,
    hT0c, hT1c, ← Nat.mul_add]

private lemma ext_rect_eq_image {k : ℕ} (hk : 1 ≤ k) (P : Finset ℂ) :
    IsExtendedRectangle (2 * k) P ↔
      ∃ (t₀ : Fin (4 * k)) (d : Fin 4 → ℕ),
        IsRectSupportTuple k t₀.val d ∧ P = rectFromTuple k t₀ d := by
  refine ⟨fun ⟨c, u, a, b, ha, hb, hu, hP, he⟩ => ?_, ?_⟩
  · obtain ⟨k', _, hkk, t₀, d, hd, hu', h2a, h2b, hc'⟩ := rect_to_support_data ha hb hu he
    have hke : k = k' := by omega
    subst hke
    refine ⟨t₀, d, hd, Finset.coe_injective ?_⟩
    rw [hP, rectFromTuple, coe_image]
    have ha' : a = (cos (rp * (d 0 : ℝ) / (2 * (k : ℝ))) +
        cos (rp * (d 2 : ℝ) / (2 * (k : ℝ)))) / 2 := by linarith
    have hb' : b = (cos (rp * (d 1 : ℝ) / (2 * (k : ℝ))) +
        cos (rp * (d 3 : ℝ) / (2 * (k : ℝ)))) / 2 := by linarith
    refine Set.image_congr fun r _ => ?_
    dsimp only; rw [hc', hu', ha', hb']
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_ofNat]
    split_ifs <;> ring1
  · rintro ⟨t₀, d, hd, rfl⟩; exact (rectFromTuple_props hk t₀ hd).1

private lemma square_count_bridge {n : ℕ} (hn : 1 ≤ n)
    (Q : (Fin 4 → ℕ) → Prop)
    (hQ_shift : ∀ (d : Fin 4 → ℕ) (s : Fin 4), Q d → Q (fun j => d (j + s)))
    (S : Set (Finset ℂ))
    (hS : S = {P | ∃ (t₀ : Fin (4 * (2 * n))) (d : Fin 4 → ℕ),
      IsSquareSupportTuple n d ∧ d 0 % 2 = t₀.val % 2 ∧ Q d ∧
        P = rectFromTuple (2 * n) t₀ d}) :
    S.ncard = n * {d | IsSquareSupportTuple n d ∧ Q d}.ncard := by
  have hk : 1 ≤ 2 * n := by omega
  have h4n : (2 : ℝ) * ((2 * n : ℕ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring1
  let Q' : (Fin 4 → ℕ) → Prop := fun d =>
    cos (rp * (d 0 : ℝ) / (4 * (n : ℝ))) + cos (rp * (d 2 : ℝ) / (4 * (n : ℝ))) =
      cos (rp * (d 1 : ℝ) / (4 * (n : ℝ))) + cos (rp * (d 3 : ℝ) / (4 * (n : ℝ))) ∧ Q d
  have hiff : ∀ (ε : ℕ) (d : Fin 4 → ℕ),
      (IsRectSupportTuple (2 * n) ε d ∧ Q' d) ↔
        (IsSquareSupportTuple n d ∧ d 0 % 2 = ε % 2 ∧ Q d) := fun ε d => by
    refine ⟨fun ⟨⟨hb, p0, p2, p1, p3, s0, _⟩, heq, hq⟩ => ?_,
      fun ⟨⟨hb, heq, hpos⟩, p0, hq⟩ => ?_⟩
    · have hp : 0 < cos (rp * (d 0 : ℝ) / (4 * (n : ℝ))) +
          cos (rp * (d 2 : ℝ) / (4 * (n : ℝ))) := by
        have h0 := (cos_add_pos_iff (m := 4 * n) (a := d 0) (b := d 2) (by omega)
          (by have := (hb 0).2; omega) (by have := (hb 2).2; omega)).mpr (by omega)
        rwa [Nat.cast_mul, Nat.cast_ofNat] at h0
      refine ⟨⟨fun j => ⟨(hb j).1, by have := (hb j).2; omega, ?_⟩, heq, hp⟩, p0, hq⟩
      fin_cases j <;> dsimp <;> omega
    · have hs0 : d 0 + d 2 < 4 * n := (cos_add_pos_iff (m := 4 * n) (by omega)
        (hb 0).2.1.le (hb 2).2.1.le).mp (by simpa [Nat.cast_mul] using hpos)
      have hs1 : d 1 + d 3 < 4 * n := (cos_add_pos_iff (m := 4 * n) (by omega)
        (hb 1).2.1.le (hb 3).2.1.le).mp (by rw [heq] at hpos; simpa [Nat.cast_mul] using hpos)
      exact ⟨⟨fun j => ⟨(hb j).1, by have := (hb j).2.1; omega⟩, p0,
        (hb 2).2.2.trans p0, by have := (hb 1).2.2; omega, by have := (hb 3).2.2; omega,
        by omega, by omega⟩, heq, hq⟩
  have h4 := four_to_one_rect_count hk Q'
    (fun d s ⟨heq, hq⟩ => ⟨by fin_cases s <;> dsimp <;> linarith,
      hQ_shift d s hq⟩)
    S (by rw [hS]
          ext P; simp only [Set.mem_ofPred]
          exact ⟨fun ⟨t, d, hs, hp, hq, hP⟩ =>
              ⟨⟨t.val, by have := t.isLt; omega⟩, d,
                ((hiff t.val d).mpr ⟨hs, hp, hq⟩).1, ((hiff t.val d).mpr ⟨hs, hp, hq⟩).2, hP⟩,
            fun ⟨t, d, hr, hq', hP⟩ =>
              have ⟨hs, hp, hq⟩ := (hiff t.val d).mp ⟨hr, hq'⟩
              ⟨⟨t.val, by have := t.isLt; omega⟩, d, hs, hp, hq, hP⟩⟩)
  have hsum : {d | IsRectSupportTuple (2 * n) 0 d ∧ Q' d}.ncard +
      {d | IsRectSupportTuple (2 * n) 1 d ∧ Q' d}.ncard =
      {d | IsSquareSupportTuple n d ∧ Q d}.ncard := by
    simp only [hiff]
    have hfin : {d | IsSquareSupportTuple n d ∧ Q d}.Finite :=
      (Fintype.piFinset fun _ : Fin 4 => range (4 * n)).finite_toSet.subset
        fun d ⟨hs, _⟩ => mem_coe.mpr (Fintype.mem_piFinset.mpr fun j =>
          mem_range.mpr (hs.1 j).2.1)
    have hu : {d | IsSquareSupportTuple n d ∧ Q d} =
        {d | IsSquareSupportTuple n d ∧ d 0 % 2 = 0 % 2 ∧ Q d} ∪
        {d | IsSquareSupportTuple n d ∧ d 0 % 2 = 1 % 2 ∧ Q d} := by
      ext d; simp only [Set.mem_ofPred, Set.mem_union]
      exact ⟨fun ⟨a, b⟩ => (Nat.mod_two_eq_zero_or_one (d 0)).elim
          (fun h => Or.inl ⟨a, h, b⟩) (fun h => Or.inr ⟨a, h, b⟩),
        fun h => h.elim (fun ⟨a, _, b⟩ => ⟨a, b⟩) (fun ⟨a, _, b⟩ => ⟨a, b⟩)⟩
    rw [← Set.ncard_union_eq (Set.disjoint_left.mpr fun d h0 h1 => by
        have := h0.2.1; have := h1.2.1; omega)
      (hfin.subset (by rw [hu]; exact Set.subset_union_left))
      (hfin.subset (by rw [hu]; exact Set.subset_union_right)), ← hu]
  rw [hsum] at h4
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 4) (by linarith)

/-- **Theorem 3 (Full Euclidean Similarity Invariance).** For every `m : ℕ` and every
orientation-preserving or orientation-reversing Euclidean similarity `similarityMap a b conjFlag`
(`a ≠ 0`) of `ℂ`, the number of squares bounded by the sides and diagonals of the transformed
regular `m`-gon equals that of the canonical unit-circumradius regular `m`-gon. -/
theorem boundedSquare_similarity_invariant (m : ℕ) {a b : ℂ} (ha : a ≠ 0) (conjFlag : Bool) :
    Set.ncard {P : Finset ℂ | IsBoundedSquareIn m (similarityMap a b conjFlag) P} =
      Set.ncard {P : Finset ℂ | IsBoundedSquare m P} := by
  have himg : ∀ {a' b' : ℂ}, a' ≠ 0 → ∀ (cf : Bool) (g : ℂ → ℂ) {P : Finset ℂ},
      IsBoundedSquareIn m g P →
      IsBoundedSquareIn m (fun z => similarityMap a' b' cf (g z))
        (P.image (similarityMap a' b' cf)) := by
    intro a' b' ha' cf g P ⟨c, u, r, hr, hu, hP, he⟩
    have han : 0 < ‖a'‖ := norm_pos_iff.mpr ha'
    let f := similarityMap a' b' cf
    have fseg : ∀ p q : ℂ, f '' segment ℝ p q = segment ℝ (f p) (f q) := fun p q => by
      ext z; simp only [segment_eq_image, Set.mem_image, Set.mem_Icc, real_smul]
      exact ⟨by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, by
          cases cf <;> simp [f, similarityMap, map_add, map_mul, conj_ofReal] <;> ring1⟩,
        by rintro ⟨s, hs, rfl⟩; exact ⟨((1 - s : ℝ) : ℂ) * p + (s : ℂ) * q, ⟨s, hs, rfl⟩, by
          cases cf <;> simp [f, similarityMap, map_add, map_mul, conj_ofReal] <;> ring1⟩⟩
    set u' : ℂ := (a' / (‖a'‖ : ℂ)) * (if cf then cJ u else u)
    have hu' : ‖u'‖ = 1 := by
      dsimp [u']; rw [norm_mul, norm_div, norm_real, Real.norm_of_nonneg han.le,
        div_self han.ne', one_mul]
      cases cf <;> simp [hu]
    have hsc : a' * (r : ℂ) = ((‖a'‖ * r : ℝ) : ℂ) * (a' / (‖a'‖ : ℂ)) := by
      have hn0 : ((‖a'‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr han.ne'; push_cast; field_simp [hn0]
    let v : ℕ → ℂ := fun k => c + (r : ℂ) * u * exp (2 * ↑rp * I * (k : ℂ) / 4)
    let w : ℕ → ℂ := fun k => f c + ((‖a'‖ * r : ℝ) : ℂ) * u' * exp (2 * ↑rp * I * (k : ℂ) / 4)
    have hfw : ∀ k : ℕ, f (v k) = w (if cf then (4 - k % 4) % 4 else k % 4) := fun k => by
      have hmod : ∀ t : ℕ, exp (2 * ↑rp * I * ((t % 4 : ℕ) : ℂ) / 4) =
          exp (2 * ↑rp * I * (t : ℂ) / 4) := fun t =>
        show root 4 ((t % 4 : ℕ) : ℤ) = root 4 (t : ℤ) from
          (root_eq_iff (by norm_num) _ _).mpr ⟨-(t / 4 : ℤ), by have := mod_add_div t 4; omega⟩
      cases cf
      · dsimp only [f, similarityMap, v, w, u']
        simp only [Bool.false_eq_true, ↓reduceIte, hmod]
        linear_combination u * exp (2 * ↑rp * I * (k : ℂ) / 4) * hsc
      · dsimp only [f, similarityMap, v, w, u']
        simp only [↓reduceIte, map_add, map_mul, conj_ofReal]
        have hce : cJ (exp (2 * ↑rp * I * (k : ℂ) / 4)) =
            exp (2 * ↑rp * I * (((4 - k % 4) % 4 : ℕ) : ℂ) / 4) := by
          change cJ (root 4 (k : ℤ)) = root 4 (((4 - k % 4) % 4 : ℕ) : ℤ)
          rw [root_conj]; exact (root_eq_iff (by norm_num) _ _).mpr ⟨-((k + 3) / 4 : ℤ), by omega⟩
        rw [hce]; linear_combination cJ u * exp (2 * ↑rp * I * (((4 - k % 4) % 4 : ℕ) : ℂ) / 4) *
          hsc
    refine ⟨f c, u', ‖a'‖ * r, mul_pos han hr, hu', ?_, fun k hk => ?_⟩
    · rw [coe_image, hP, ← Set.image_comp]
      ext z; simp only [Set.mem_image, Function.comp_apply, mem_coe, mem_range]
      exact ⟨by rintro ⟨k, _, rfl⟩; exact ⟨if cf then (4 - k % 4) % 4 else k % 4,
          by cases cf <;> simp <;> omega, (hfw k).symm⟩,
        by rintro ⟨k, hk, rfl⟩; exact ⟨if cf then (4 - k) % 4 else k,
          by cases cf <;> simp <;> omega,
          (hfw _).trans (by congr 1; cases cf <;> simp <;> omega)⟩⟩
    · have hk4 := mem_range.mp hk
      cases cf
      · obtain ⟨i, j, hij, hs⟩ := he k hk
        have e1 : w k = f (v k) := by rw [hfw k]; simp [mod_eq_of_lt hk4]
        have e2 : w ((k + 1) % 4) = f (v ((k + 1) % 4)) := by rw [hfw]; simp
        refine ⟨i, j, hij, ?_⟩
        change segment ℝ (w k) (w ((k + 1) % 4)) ⊆ _
        rw [e1, e2, ← fseg, ← fseg]; exact Set.image_mono hs
      · set k' := (7 - k) % 4
        obtain ⟨i, j, hij, hs⟩ := he k' (mem_range.mpr (mod_lt _ (by norm_num)))
        have e1 : w ((k + 1) % 4) = f (v k') := by
          rw [hfw k']; simp only [↓reduceIte]; congr 1; dsimp [k']; omega
        have e2 : w k = f (v ((k' + 1) % 4)) := by
          rw [hfw ((k' + 1) % 4)]; simp only [↓reduceIte]; congr 1; dsimp [k']; omega
        refine ⟨i, j, hij, ?_⟩
        rw [segment_symm]; change segment ℝ (w ((k + 1) % 4)) (w k) ⊆ _
        rw [e1, e2, ← fseg, ← fseg]; exact Set.image_mono hs
  set f := similarityMap a b conjFlag
  let finv : ℂ → ℂ := if conjFlag
    then similarityMap (cJ a⁻¹) (-cJ (a⁻¹ * b)) true
    else similarityMap a⁻¹ (-a⁻¹ * b) false
  have hli : ∀ z : ℂ, finv (f z) = z := fun z => by
    cases conjFlag
    · dsimp [f, finv, similarityMap]; field_simp [ha]; ring1
    · dsimp [f, finv, similarityMap]
      have hca : cJ a ≠ 0 := (map_ne_zero_iff cJ cJ.injective).mpr ha
      simp only [map_add, map_mul, map_inv₀, Complex.conj_conj]; field_simp [ha, hca]; ring1
  have hri : ∀ z : ℂ, f (finv z) = z := fun z => by
    cases conjFlag
    · dsimp [f, finv, similarityMap]; field_simp [ha]; ring1
    · dsimp [f, finv, similarityMap]
      have hca : cJ a ≠ 0 := (map_ne_zero_iff cJ cJ.injective).mpr ha
      simp only [map_add, map_mul, map_inv₀, map_neg, Complex.conj_conj]; field_simp [ha, hca]
      ring1
  have hinj : Injective f := fun x y h => by rw [← hli x, h, hli]
  have hbij : Set.BijOn (fun P : Finset ℂ => P.image f)
      {P : Finset ℂ | IsBoundedSquare m P} {P : Finset ℂ | IsBoundedSquareIn m f P} := by
    refine ⟨fun P hP => himg ha conjFlag id hP,
      fun P₁ _ P₂ _ h => Finset.ext fun z => by
        simpa [mem_image, hinj.eq_iff] using Finset.ext_iff.mp h (f z),
      fun Q hQ => ⟨Q.image finv, ?_, ?_⟩⟩
    · have hQ' : IsBoundedSquareIn m (fun z => finv (f z)) (Q.image finv) := by
        cases conjFlag
        · simpa [finv] using himg (inv_ne_zero ha) false f hQ
        · simpa [finv] using himg ((map_ne_zero_iff cJ cJ.injective).mpr (inv_ne_zero ha))
            true f hQ
      rwa [show (fun z => finv (f z)) = id from funext hli] at hQ'
    · ext z; simp only [mem_image]
      exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [hri], fun hz => ⟨finv z, ⟨z, hz, rfl⟩, hri z⟩⟩
  exact hbij.ncard_eq.symm

private lemma bounded_square_set_eq {n : ℕ} (hn : 1 ≤ n) :
    {P : Finset ℂ | IsBoundedSquare (4 * n) P} =
      {P | ∃ (t₀ : Fin (4 * (2 * n))) (d : Fin 4 → ℕ),
        IsSquareSupportTuple n d ∧ d 0 % 2 = t₀.val % 2 ∧ InSquareDisk n d ∧
          P = rectFromTuple (2 * n) t₀ d} ∧
    {P : Finset ℂ | IsExtendedSquare (4 * n) P} =
      {P | ∃ (t₀ : Fin (4 * (2 * n))) (d : Fin 4 → ℕ),
        IsSquareSupportTuple n d ∧ d 0 % 2 = t₀.val % 2 ∧ True ∧
          P = rectFromTuple (2 * n) t₀ d} := by
  have hk : 1 ≤ 2 * n := by omega
  have h42 : 4 * n = 2 * (2 * n) := by ring1
  have h84 : 4 * (2 * n) = 8 * n := by ring1
  have hrc : (2 : ℝ) * ((2 * n : ℕ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring1
  have hext_iff : ∀ P : Finset ℂ, IsExtendedSquare (4 * n) P ↔
      ∃ (t₀ : Fin (4 * (2 * n))) (d : Fin 4 → ℕ),
        IsSquareSupportTuple n d ∧ d 0 % 2 = t₀.val % 2 ∧ P = rectFromTuple (2 * n) t₀ d := by
    intro P
    refine ⟨fun hs => ?_, ?_⟩
    · have hr : IsExtendedRectangle (2 * (2 * n)) P := by
        obtain ⟨c, u, a, ha, hu, hP, he⟩ := (square_iff_eq_rect (4 * n) P).2.mp hs
        rw [← h42]; exact ⟨c, u, a, a, ha, ha, hu, hP, he⟩
      obtain ⟨t₀, d, hd, rfl⟩ := (ext_rect_eq_image hk P).mp hr
      have hceq := (rectFromTuple_props hk t₀ hd).2.2.1.mp (by rwa [← h42])
      rw [hrc] at hceq
      have hpos : 0 < cos (rp * (d 0 : ℝ) / (4 * (n : ℝ))) +
          cos (rp * (d 2 : ℝ) / (4 * (n : ℝ))) := by
        have h0 := (cos_add_pos_iff (m := 4 * n) (a := d 0) (b := d 2) (by omega)
          (by have := (hd.1 0).2; omega) (by have := (hd.1 2).2; omega)).mpr
          (by have := hd.2.2.2.2.2.1; omega)
        rwa [Nat.cast_mul, Nat.cast_ofNat] at h0
      refine ⟨t₀, d, ⟨fun j => ⟨(hd.1 j).1, by have := (hd.1 j).2; omega, ?_⟩,
        hceq, hpos⟩, hd.2.1, rfl⟩
      have := hd.2.1; have := hd.2.2.1; have := hd.2.2.2.1; have := hd.2.2.2.2.1
      fin_cases j <;> dsimp <;> omega
    · rintro ⟨t₀, d, hs, hp, rfl⟩
      have hs0 : d 0 + d 2 < 4 * n := (cos_add_pos_iff (m := 4 * n) (by omega)
        (hs.1 0).2.1.le (hs.1 2).2.1.le).mp (by simpa [Nat.cast_mul] using hs.2.2)
      have hs1 : d 1 + d 3 < 4 * n := (cos_add_pos_iff (m := 4 * n) (by omega)
        (hs.1 1).2.1.le (hs.1 3).2.1.le).mp
        (by have h := hs.2.2; rw [hs.2.1] at h; simpa [Nat.cast_mul] using h)
      have hd : IsRectSupportTuple (2 * n) t₀.val d :=
        ⟨fun j => ⟨(hs.1 j).1, by have := (hs.1 j).2.1; omega⟩, hp, (hs.1 2).2.2.trans hp,
          by have := (hs.1 1).2.2; omega, by have := (hs.1 3).2.2; omega, by omega, by omega⟩
      rw [h42]
      exact (rectFromTuple_props hk ⟨t₀.val, by have := t₀.isLt; omega⟩ hd).2.2.1.mpr
        (by rw [hrc]; exact hs.2.1)
  refine ⟨Set.ext fun P => ?_, Set.ext fun P => by simpa using hext_iff P⟩
  simp only [Set.mem_ofPred]
  refine ⟨fun hb => ?_, ?_⟩
  · have he : IsExtendedSquare (4 * n) P := by
      obtain ⟨c, u, r, hr, hu, hP, hseg⟩ := hb
      exact ⟨c, u, r, hr, hu, hP, fun k hk => by
        obtain ⟨i, j, hij, hs⟩ := hseg k hk
        exact ⟨i, j, hij, hs.trans (segment_sub_line _ i j)⟩⟩
    obtain ⟨t₀, d, hs, hp, rfl⟩ := (hext_iff P).mp he
    have hs0 : d 0 + d 2 < 4 * n := (cos_add_pos_iff (m := 4 * n) (by omega)
      (hs.1 0).2.1.le (hs.1 2).2.1.le).mp (by simpa [Nat.cast_mul] using hs.2.2)
    have hs1 : d 1 + d 3 < 4 * n := (cos_add_pos_iff (m := 4 * n) (by omega)
      (hs.1 1).2.1.le (hs.1 3).2.1.le).mp
      (by have h := hs.2.2; rw [hs.2.1] at h; simpa [Nat.cast_mul] using h)
    have hd : IsRectSupportTuple (2 * n) t₀.val d :=
      ⟨fun j => ⟨(hs.1 j).1, by have := (hs.1 j).2.1; omega⟩, hp, (hs.1 2).2.2.trans hp,
        by have := (hs.1 1).2.2; omega, by have := (hs.1 3).2.2; omega, by omega, by omega⟩
    have hbr : IsBoundedRectangle (2 * (2 * n)) (rectFromTuple (2 * n) t₀ d) := by
      obtain ⟨c, u, a, ha, hu, hP, hseg⟩ := (square_iff_eq_rect (4 * n) _).1.mp hb
      rw [← h42]; exact ⟨c, u, a, a, ha, ha, hu, hP, hseg⟩
    have hrd := (rectFromTuple_props hk ⟨t₀.val, by have := t₀.isLt; omega⟩ hd).2.1.mp hbr
    exact ⟨t₀, d, hs, hp, fun j => by have := hrd j; omega, rfl⟩
  · rintro ⟨t₀, d, hs, hp, hdisk, rfl⟩
    have hs0 : d 0 + d 2 < 4 * n := (cos_add_pos_iff (m := 4 * n) (by omega)
      (hs.1 0).2.1.le (hs.1 2).2.1.le).mp (by simpa [Nat.cast_mul] using hs.2.2)
    have hs1 : d 1 + d 3 < 4 * n := (cos_add_pos_iff (m := 4 * n) (by omega)
      (hs.1 1).2.1.le (hs.1 3).2.1.le).mp
      (by have h := hs.2.2; rw [hs.2.1] at h; simpa [Nat.cast_mul] using h)
    have hd : IsRectSupportTuple (2 * n) t₀.val d :=
      ⟨fun j => ⟨(hs.1 j).1, by have := (hs.1 j).2.1; omega⟩, hp, (hs.1 2).2.2.trans hp,
        by have := (hs.1 1).2.2; omega, by have := (hs.1 3).2.2; omega, by omega, by omega⟩
    have hbr := (rectFromTuple_props hk ⟨t₀.val, by have := t₀.isLt; omega⟩ hd).2.1.mpr
      (fun j => by have := hdisk j; omega)
    have heq := hs.2.1
    rw [h42, (square_iff_eq_rect (2 * (2 * n)) _).1]
    set h : Fin 4 → ℝ := fun j => cos (rp * (d j : ℝ) / (4 * (n : ℝ)))
    set a := (h 0 + h 2) / 2
    have hab : (h 1 + h 3) / 2 = a := by dsimp [a, h]; linarith
    have ha : 0 < a := by have := hs.2.2; dsimp [a, h]; linarith
    let u := root (8 * n) (t₀.val : ℤ)
    let c : ℂ := u * ((((h 0 - h 2) / 2 : ℝ) : ℂ) + (((h 1 - h 3) / 2 : ℝ) : ℂ) * I)
    have hP_eq : (rectFromTuple (2 * n) t₀ d : Set ℂ) =
        (fun r : ℕ => c + u * ((if r = 0 ∨ r = 1 then (a : ℂ) else -(a : ℂ)) +
          (if r = 1 ∨ r = 2 then (a : ℂ) else -(a : ℂ)) * I)) '' (range 4 : Set ℕ) := by
      simp only [rectFromTuple, coe_image, h84, hrc]
      refine Set.image_congr fun r _ => ?_
      set b : ℝ := a
      have ha' : a = (h 0 + h 2) / 2 := rfl
      have hb' : b = (h 1 + h 3) / 2 := hab.symm
      change _ = c + u * ((if r = 0 ∨ r = 1 then (a : ℂ) else -(a : ℂ)) +
        (if r = 1 ∨ r = 2 then (b : ℂ) else -(b : ℂ)) * I)
      dsimp only [c, u]; rw [ha', hb']
      simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_ofNat]
      split_ifs <;> ring1
    have hnorm_all : ∀ z ∈ rectFromTuple (2 * n) t₀ d, ‖z‖ ≤ 1 := fun z hz => by
      obtain ⟨c', u', a', b', _, _, _, hP', he'⟩ := hbr
      have hz' : z ∈ (rectFromTuple (2 * n) t₀ d : Set ℂ) := hz
      rw [hP'] at hz'; obtain ⟨r, hr, rfl⟩ := hz'
      obtain ⟨i₁, i₂, hij, hsub⟩ := he' r hr
      obtain ⟨_, _, _, _, _, _, _, hseg⟩ := chord_to_support hij
      exact (hseg ▸ hsub (left_mem_segment ℝ _ _)).2
    have hex : IsExtendedSquare (4 * n) (rectFromTuple (2 * n) t₀ d) :=
      (hext_iff _).mpr ⟨t₀, d, hs, hp, rfl⟩
    rw [h42] at hex
    refine ⟨c, u, a, ha, root_norm _ _, hP_eq, fun r hr => ?_⟩
    set tj := t₀.val + 2 * n * r
    have hpar : d ⟨r, mem_range.mp hr⟩ % 2 = tj % 2 := by
      rw [(hs.1 ⟨r, mem_range.mp hr⟩).2.2, hp,
        show tj = t₀.val + 2 * (n * r) by dsimp [tj]; ring1, Nat.add_mul_mod_self_left]
    have ⟨hij, _, hseg⟩ := chord_support_core (m := 2 * (2 * n)) (by omega) tj
      (d ⟨r, mem_range.mp hr⟩) (hs.1 _).1 (by have := (hs.1 ⟨r, mem_range.mp hr⟩).2.1; omega) hpar
    have hrw : root (2 * (2 * (2 * n))) (tj : ℤ) = u * I ^ r := by
      dsimp only [u, tj]
      rw [show 2 * (2 * (2 * n)) = 8 * n by ring1, Nat.cast_add, root_add]
      congr 1; rw [← root_quarter, root_pow, one_mul, show 8 * n = (2 * n) * 4 by ring1,
        ← root_mul_left (by omega : 2 * n ≠ 0) 4 (r : ℤ)]; push_cast; rfl
    have hucu : u * cJ u = 1 := by rw [mul_conj, Complex.normSq_eq_norm_sq, root_norm]; simp
    let wv : ℕ → ℂ := fun m => c + u * ((if m = 0 ∨ m = 1 then (a : ℂ) else -(a : ℂ)) +
      (if m = 1 ∨ m = 2 then (a : ℂ) else -(a : ℂ)) * I)
    have hre : ∀ m : ℕ, m = r ∨ m = (r + 1) % 4 →
        (wv m * cJ (u * I ^ r)).re = h ⟨r, mem_range.mp hr⟩ := fun m hmc => by
      have hvw : wv m = u * ((if m = 0 ∨ m = 1 then (h 0 : ℂ) else -(h 2 : ℂ)) +
          (if m = 1 ∨ m = 2 then (h 1 : ℂ) else -(h 3 : ℂ)) * I) := by
        set b : ℝ := a
        have ha' : a = (h 0 + h 2) / 2 := rfl
        have hb' : b = (h 1 + h 3) / 2 := hab.symm
        change c + u * ((if m = 0 ∨ m = 1 then (a : ℂ) else -(a : ℂ)) +
          (if m = 1 ∨ m = 2 then (b : ℂ) else -(b : ℂ)) * I) = _
        dsimp only [c]; rw [ha', hb']
        simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_ofNat]
        split_ifs <;> ring1
      set z0 : ℂ := (if m = 0 ∨ m = 1 then (h 0 : ℂ) else -(h 2 : ℂ)) +
        (if m = 1 ∨ m = 2 then (h 1 : ℂ) else -(h 3 : ℂ)) * I
      rw [hvw, map_mul, show u * z0 * (cJ u * cJ (I ^ r)) =
        (u * cJ u) * (z0 * cJ (I ^ r)) by ring1, hucu, one_mul]
      dsimp only [z0]
      have hr4 : r < 4 := mem_range.mp hr
      rcases hmc with hm0 | hm0 <;> (rw [hm0]; interval_cases r <;> simp [pow_succ])
    have hwn : ∀ m ∈ range 4, ‖wv m‖ ≤ 1 := fun m hm => by
      have hmem : wv m ∈ (rectFromTuple (2 * n) t₀ d : Set ℂ) := by
        rw [hP_eq]; exact ⟨m, hm, rfl⟩
      exact hnorm_all _ (mem_coe.mp hmem)
    refine ⟨_, _, hij, ?_⟩
    dsimp only; rw [hseg, hrw, show ((2 * (2 * n) : ℕ) : ℝ) = 4 * (n : ℝ) by push_cast; ring1]
    exact (seg_sub_halfline (hre r (Or.inl rfl)) (hre ((r + 1) % 4) (Or.inr rfl))).2
      (hwn r hr) (hwn ((r + 1) % 4) (mem_range.mpr (mod_lt _ (by norm_num))))

/-- **Theorem 4 (Exact Closed Form of OEIS A402844).** For every `n ≥ 1`, the number `a402844 n`
of squares bounded by the sides and diagonals of a regular `4n`-gon is given by the exact mod-30
quasi-polynomial conjectured by Pietro Tiaraju Giavarina dos Santos (November 27, 2026). -/
theorem oeis_a402844 (n : ℕ) (hn : 1 ≤ n) :
    a402844 n =
      n ^ 2 * (2 * n - 1) +
        (if n % 3 = 0 then
          if n % 2 = 1 then 4 * n * (n - 3) / 3 else 4 * n ^ 2 / 3
        else 0) +
        (if n % 15 = 0 then 32 * n else 0) := by
  unfold a402844
  rw [square_count_bridge hn (InSquareDisk n)
    (fun d s hd j => by simpa [add_right_comm] using hd (j + s))
    _ (bounded_square_set_eq hn).1]
  have hfin : ∀ P : (Fin 4 → ℕ) → Prop,
      (∀ d, P d → IsSquareSupportTuple n d) → {d | P d}.Finite := fun P hP =>
    (Fintype.piFinset fun _ : Fin 4 => range (4 * n)).finite_toSet.subset
      fun d hd => by simp [((hP d hd).1 _).2.1]
  have hu : {d | IsSquareSupportTuple n d ∧ InSquareDisk n d} =
      ({d | IsOrthogonalTuple n d ∧ InSquareDisk n d} ∪
       {d | IsTrigonalTuple n d ∧ InSquareDisk n d}) ∪
      {d | IsPentInDiskTuple n d} := by
    ext d; simp only [Set.mem_ofPred, Set.mem_union]
    have ⟨h1, _, h3⟩ := four_cosine_vanishing_classification n hn d
    have hfd := families_inDisk_iff hn d
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h3.mp h with ho | ⟨q, t, hnq, hte, ht2, hqt, htle, horb⟩ | hpi
      · exact Or.inl (Or.inl ho)
      · have htr : IsTrigonalTuple n d := ⟨q, t, hnq, hte, ht2, htle, Or.inr (Or.inr horb)⟩
        exact Or.inl (Or.inr ⟨htr, (hfd.1 htr).mpr ⟨q, t, hnq, hte, ht2, hqt, htle, horb⟩⟩)
      · exact Or.inr hpi
    · rcases h with (⟨ho, hd⟩ | ⟨htr, hd⟩) | hpi
      · exact ⟨h1.mpr (Or.inl ho), hd⟩
      · exact ⟨h1.mpr (Or.inr (Or.inl htr)), hd⟩
      · exact ⟨h1.mpr (Or.inr (Or.inr (Or.inl hpi))), hfd.2.1 hpi⟩
  have hfo := hfin (fun d => IsOrthogonalTuple n d ∧ InSquareDisk n d)
    fun d h => (four_cosine_vanishing_classification n hn d).1.mpr (Or.inl h.1)
  have hft := hfin (fun d => IsTrigonalTuple n d ∧ InSquareDisk n d) fun d h =>
    (four_cosine_vanishing_classification n hn d).1.mpr (Or.inr (Or.inl h.1))
  have hfp := hfin _ fun d h =>
    (four_cosine_vanishing_classification n hn d).1.mpr (Or.inr (Or.inr (Or.inl h)))
  have hd1 : Disjoint {d | IsOrthogonalTuple n d ∧ InSquareDisk n d}
      {d | IsTrigonalTuple n d ∧ InSquareDisk n d} :=
    Set.disjoint_left.mpr fun d h1 h2 => (five_families_disjoint hn d).1 ⟨h1.1, h2.1⟩
  have hd2 : Disjoint ({d | IsOrthogonalTuple n d ∧ InSquareDisk n d} ∪
      {d | IsTrigonalTuple n d ∧ InSquareDisk n d}) {d | IsPentInDiskTuple n d} :=
    Set.disjoint_right.mpr fun d hp h12 => h12.elim
      (fun ho => (five_families_disjoint hn d).2.1 ⟨ho.1, hp⟩)
      (fun ht => (five_families_disjoint hn d).2.2.2.2.1 ⟨ht.1, hp⟩)
  rw [hu, Set.ncard_union_eq hd2 (hfo.union hft) hfp, Set.ncard_union_eq hd1 hfo hft,
    (orthogonal_ncard hn).2.2.1, (trigonal_sporadic_ncard hn).2.1,
    (trigonal_sporadic_ncard hn).2.2.1]
  have hc_mul : n * (if n % 3 = 0 then if n % 2 = 1 then 4 * (n - 3) / 3 else 4 * n / 3 else 0) =
      (if n % 3 = 0 then if n % 2 = 1 then 4 * n * (n - 3) / 3 else 4 * n ^ 2 / 3 else 0) := by
    split_ifs with h3 h2
    · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h3
      rw [show 4 * (3 * q - 3) = 3 * (4 * (q - 1)) by omega,
        show 4 * (3 * q) * (3 * q - 3) = 3 * (3 * q * (4 * (q - 1))) by
          rcases q with _ | m; · omega
          simp only [show 3 * (m + 1) - 3 = 3 * m by omega, Nat.add_sub_cancel]; ring1,
        Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
    · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h3
      rw [show 4 * (3 * q) = 3 * (4 * q) by ring1,
        show 4 * (3 * q) ^ 2 = 3 * (3 * q * (4 * q)) by ring1,
        Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
    · simp
  have hd_mul : n * (if n % 15 = 0 then 32 else 0) = (if n % 15 = 0 then 32 * n else 0) := by
    split_ifs <;> ring1
  rw [Nat.mul_add, Nat.mul_add, hc_mul, hd_mul]
  congr 2; ring1

/-- **Theorem 5 (Geometric Decomposition, Chirality Dichotomy, and Linear Recurrence).** For every
`n ≥ 1`, `a402844 n` splits into `n ^ 2` concentric squares, `2 * n ^ 2 * (n - 1)` off-center
`D_{4n}`-achiral squares, and `c(n) + d(n)` chiral squares (with chiral bounded squares existing
if and only if `3 ∣ n ∧ 6 ≤ n`); moreover, `a402844` has constant third period-30 difference
`324000` and satisfies the homogeneous order-120 linear recurrence `(Δ₃₀⁴ a402844)(n) = 0`. -/
theorem a402844_decomposition_and_recurrence (n : ℕ) (hn : 1 ≤ n) :
    Set.ncard {P : Finset ℂ | IsConcentricBoundedSquare n P} = n ^ 2 ∧
    Set.ncard {P : Finset ℂ | IsAchiralBoundedSquare n P ∧ ¬ IsConcentricBoundedSquare n P} =
      2 * n ^ 2 * (n - 1) ∧
    Set.ncard {P : Finset ℂ | IsAchiralBoundedSquare n P} = n ^ 2 * (2 * n - 1) ∧
    Set.ncard {P : Finset ℂ | IsBoundedSquare (4 * n) P ∧ ¬ IsAchiralBoundedSquare n P} =
      (if n % 3 = 0 then
        if n % 2 = 1 then 4 * n * (n - 3) / 3 else 4 * n ^ 2 / 3
      else 0) + (if n % 15 = 0 then 32 * n else 0) ∧
    ((∃ P : Finset ℂ, IsBoundedSquare (4 * n) P ∧ ¬ IsAchiralBoundedSquare n P) ↔
      3 ∣ n ∧ 6 ≤ n) ∧
    (a402844 (n + 90) : ℤ) - 3 * (a402844 (n + 60) : ℤ) +
      3 * (a402844 (n + 30) : ℤ) - (a402844 n : ℤ) = 324000 ∧
    (a402844 (n + 120) : ℤ) - 4 * (a402844 (n + 90) : ℤ) + 6 * (a402844 (n + 60) : ℤ) -
      4 * (a402844 (n + 30) : ℤ) + (a402844 n : ℤ) = 0 := by
  have hk : 1 ≤ 2 * n := by omega
  have hsupp_rect : ∀ (t₀ : Fin (4 * (2 * n))) (d : Fin 4 → ℕ),
      IsSquareSupportTuple n d → d 0 % 2 = t₀.val % 2 →
      IsRectSupportTuple (2 * n) t₀.val d := fun t₀ d hs hp => by
    have hs0 : d 0 + d 2 < 4 * n := (cos_add_pos_iff (m := 4 * n) (by omega)
      (hs.1 0).2.1.le (hs.1 2).2.1.le).mp (by simpa [Nat.cast_mul] using hs.2.2)
    have hs1 : d 1 + d 3 < 4 * n := (cos_add_pos_iff (m := 4 * n) (by omega)
      (hs.1 1).2.1.le (hs.1 3).2.1.le).mp
      (by rw [Nat.cast_mul, Nat.cast_ofNat, ← hs.2.1]; exact hs.2.2)
    exact ⟨fun j => ⟨(hs.1 j).1, by have := (hs.1 j).2.1; omega⟩, hp, (hs.1 2).2.2.trans hp,
      by have := (hs.1 1).2.2; omega, by have := (hs.1 3).2.2; omega, by omega, by omega⟩
  have hach_iff : ∀ d : Fin 4 → ℕ, IsSquareSupportTuple n d →
      ((d 0 = d 2 ∨ d 1 = d 3 ∨ (d 0 = d 1 ∧ d 2 = d 3) ∨ (d 0 = d 3 ∧ d 2 = d 1)) ↔
        IsOrthogonalTuple n d) := fun d hs => by
    refine ⟨fun h => ?_, fun ho => ho.2.2.2.2.elim (fun h => Or.inr (Or.inr (Or.inl h)))
      (fun h => Or.inr (Or.inr (Or.inr h)))⟩
    by_contra hno
    have hcls := ((four_cosine_vanishing_classification n hn d).1.mp hs).resolve_left hno
    have hinj : ∀ i j : Fin 4, d i = d j → i = j := by
      rcases hcls with ⟨q, t, rfl, _, _, _, h1 | h1 | h1⟩ | ⟨h15, g, hg, hd⟩ |
        ⟨h15, g, hg, hd⟩ | ⟨h21, g, hg, hd⟩
      · exact tuple_has_distinct h1 (by simp [quad]; omega)
      · exact tuple_has_distinct h1 (by simp [quad]; omega)
      · exact tuple_has_distinct h1 (by simp [quad]; omega)
      · have hkp : 0 < n / 15 := Nat.div_pos (Nat.le_of_dvd hn h15) (by norm_num)
        simp only [sporadicPentInDisk, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl <;>
          exact tuple_has_distinct hd (by simp only [quad_0, quad_1, quad_2, quad_3]; omega)
      · have hkp : 0 < n / 15 := Nat.div_pos (Nat.le_of_dvd hn h15) (by norm_num)
        simp only [sporadicPentExt, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl <;>
          exact tuple_has_distinct hd (by simp only [quad_0, quad_1, quad_2, quad_3]; omega)
      · have hkp : 0 < n / 21 := Nat.div_pos (Nat.le_of_dvd hn h21) (by norm_num)
        simp only [sporadicHeptExt, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;>
          exact tuple_has_distinct hd (by simp only [quad_0, quad_1, quad_2, quad_3]; omega)
    rcases h with e | e | ⟨e, _⟩ | ⟨e, _⟩
    · exact absurd (congr_arg Fin.val (hinj 0 2 e)) (by norm_num)
    · exact absurd (congr_arg Fin.val (hinj 1 3 e)) (by norm_num)
    · exact absurd (congr_arg Fin.val (hinj 0 1 e)) (by norm_num)
    · exact absurd (congr_arg Fin.val (hinj 0 3 e)) (by norm_num)
  have hconc_count : {P : Finset ℂ | IsConcentricBoundedSquare n P}.ncard = n ^ 2 := by
    have heq : {P : Finset ℂ | IsConcentricBoundedSquare n P} =
        {P | ∃ (t₀ : Fin (4 * (2 * n))) (d : Fin 4 → ℕ),
          IsSquareSupportTuple n d ∧ d 0 % 2 = t₀.val % 2 ∧
            (InSquareDisk n d ∧ d 0 = d 2 ∧ d 1 = d 3) ∧ P = rectFromTuple (2 * n) t₀ d} := by
      ext P; simp only [IsConcentricBoundedSquare, Set.mem_ofPred]
      have hbs : IsBoundedSquare (4 * n) P ↔ _ := Set.ext_iff.mp (bounded_square_set_eq hn).1 P
      rw [hbs]; simp only [Set.mem_ofPred]
      exact ⟨by rintro ⟨⟨t₀, d, hs, hp, hd, rfl⟩, hc⟩
                have hr := hsupp_rect t₀ d hs hp
                exact ⟨t₀, d, hs, hp, ⟨hd,
                  (rectFromTuple_props hk ⟨t₀.val, by have := t₀.isLt; omega⟩ hr).2.2.2.1.mp hc⟩,
                  rfl⟩,
        by rintro ⟨t₀, d, hs, hp, ⟨hd, he⟩, rfl⟩
           have hr := hsupp_rect t₀ d hs hp
           exact ⟨⟨t₀, d, hs, hp, hd, rfl⟩,
             (rectFromTuple_props hk ⟨t₀.val, by have := t₀.isLt; omega⟩ hr).2.2.2.1.mpr he⟩⟩
    rw [square_count_bridge hn (fun d => InSquareDisk n d ∧ d 0 = d 2 ∧ d 1 = d 3)
      (fun d s ⟨hd, e0, e1⟩ => ⟨fun j => by simpa [add_right_comm] using hd (j + s),
        by fin_cases s <;> simp [e0, e1], by fin_cases s <;> simp [e0, e1]⟩) _ heq]
    have hset : {d | IsSquareSupportTuple n d ∧ InSquareDisk n d ∧ d 0 = d 2 ∧ d 1 = d 3} =
        {d | IsOrthogonalTuple n d ∧ d 0 = d 2 ∧ InSquareDisk n d} := by
      ext d; simp only [Set.mem_ofPred]
      exact ⟨fun ⟨hs, hd, e0, _⟩ => ⟨(hach_iff d hs).mp (Or.inl e0), e0, hd⟩,
        fun ⟨ho, e0, hd⟩ => ⟨(four_cosine_vanishing_classification n hn d).1.mpr (Or.inl ho),
          hd, e0, by have := ho.2.2.2.2; omega⟩⟩
    rw [hset, (orthogonal_ncard hn).1, sq]
  have hach_count : {P : Finset ℂ | IsAchiralBoundedSquare n P}.ncard = n ^ 2 * (2 * n - 1) := by
    have heq : {P : Finset ℂ | IsAchiralBoundedSquare n P} =
        {P | ∃ (t₀ : Fin (4 * (2 * n))) (d : Fin 4 → ℕ),
          IsSquareSupportTuple n d ∧ d 0 % 2 = t₀.val % 2 ∧
            (InSquareDisk n d ∧ IsOrthogonalTuple n d) ∧ P = rectFromTuple (2 * n) t₀ d} := by
      ext P; simp only [IsAchiralBoundedSquare, Set.mem_ofPred]
      have hbs : IsBoundedSquare (4 * n) P ↔ _ := Set.ext_iff.mp (bounded_square_set_eq hn).1 P
      rw [hbs]; simp only [Set.mem_ofPred]
      have h42 : 4 * n = 2 * (2 * n) := by ring1
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨t₀, d, hs, hp, hd, rfl⟩, k₀, hk₀⟩
        have hr := hsupp_rect t₀ d hs hp
        have hsym := (rectFromTuple_props hk ⟨t₀.val, by have := t₀.isLt; omega⟩ hr).2.2.2.2.1.mp
          ⟨⟨k₀.val, by have := k₀.isLt; omega⟩, by simpa [← h42] using hk₀⟩
        exact ⟨t₀, d, hs, hp, ⟨hd, (hach_iff d hs).mp hsym⟩, rfl⟩
      · rintro ⟨t₀, d, hs, hp, ⟨hd, ho⟩, rfl⟩
        have hr := hsupp_rect t₀ d hs hp
        obtain ⟨k₀, hk₀⟩ :=
          (rectFromTuple_props hk ⟨t₀.val, by have := t₀.isLt; omega⟩ hr).2.2.2.2.1.mpr
            ((hach_iff d hs).mpr ho)
        exact ⟨⟨t₀, d, hs, hp, hd, rfl⟩, ⟨k₀.val, by have := k₀.isLt; omega⟩,
          by simpa [← h42] using hk₀⟩
    rw [square_count_bridge hn (fun d => InSquareDisk n d ∧ IsOrthogonalTuple n d)
      (fun d s ⟨hd, h0, h2, hp, hlt, heq'⟩ =>
        ⟨fun j => by simpa [add_right_comm] using hd (j + s),
         by
           fin_cases s <;> dsimp [IsOrthogonalTuple] <;>
             (rcases heq' with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega)⟩) _ heq]
    have hset : {d | IsSquareSupportTuple n d ∧ InSquareDisk n d ∧ IsOrthogonalTuple n d} =
        {d | IsOrthogonalTuple n d ∧ InSquareDisk n d} := by
      ext d; simp only [Set.mem_ofPred]
      exact ⟨fun ⟨_, hd, ho⟩ => ⟨ho, hd⟩,
        fun ⟨ho, hd⟩ => ⟨(four_cosine_vanishing_classification n hn d).1.mpr (Or.inl ho), hd, ho⟩⟩
    rw [hset, (orthogonal_ncard hn).2.2.1]; ring1
  have hconc_sub_ach : {P | IsConcentricBoundedSquare n P} ⊆ {P | IsAchiralBoundedSquare n P} := by
    rintro P ⟨hb, hc⟩
    have hbs : IsBoundedSquare (4 * n) P ↔ _ := Set.ext_iff.mp (bounded_square_set_eq hn).1 P
    rw [hbs] at hb
    obtain ⟨t₀, d, hs, hp, _, rfl⟩ := hb
    have hr := hsupp_rect t₀ d hs hp
    have ⟨e0, _⟩ := (rectFromTuple_props hk ⟨t₀.val, by have := t₀.isLt; omega⟩ hr).2.2.2.1.mp hc
    obtain ⟨k₀, hk₀⟩ :=
      (rectFromTuple_props hk ⟨t₀.val, by have := t₀.isLt; omega⟩ hr).2.2.2.2.1.mpr (Or.inl e0)
    have h42 : 4 * n = 2 * (2 * n) := by ring1
    exact ⟨(Set.ext_iff.mp (bounded_square_set_eq hn).1 _).mpr ⟨t₀, d, hs, hp, ‹_›, rfl⟩,
      ⟨k₀.val, by have := k₀.isLt; omega⟩, by simpa [← h42] using hk₀⟩
  have hBfin : {P : Finset ℂ | IsBoundedSquare (4 * n) P}.Finite := by
    refine Set.finite_of_ncard_ne_zero ?_
    change a402844 n ≠ 0; rw [oeis_a402844 n hn]
    have : 1 ≤ n ^ 2 * (2 * n - 1) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    omega
  have hAfin : {P | IsAchiralBoundedSquare n P}.Finite := hBfin.subset fun _ h => h.1
  have hoff_count :
      {P | IsAchiralBoundedSquare n P ∧ ¬ IsConcentricBoundedSquare n P}.ncard =
        2 * n ^ 2 * (n - 1) := by
    have hadd := Set.ncard_union_eq
      (s := {P | IsConcentricBoundedSquare n P})
      (t := {P | IsAchiralBoundedSquare n P ∧ ¬ IsConcentricBoundedSquare n P})
      (Set.disjoint_left.mpr fun P h1 h2 => h2.2 h1)
      (hAfin.subset hconc_sub_ach) (hAfin.subset fun _ h => h.1)
    have hu : {P | IsConcentricBoundedSquare n P} ∪
        {P | IsAchiralBoundedSquare n P ∧ ¬ IsConcentricBoundedSquare n P} =
        {P | IsAchiralBoundedSquare n P} := by
      ext P; simp only [Set.mem_union, Set.mem_ofPred]
      exact ⟨fun h => h.elim (fun hc => hconc_sub_ach hc) fun ha => ha.1,
        fun ha => by by_cases hc : IsConcentricBoundedSquare n P <;> tauto⟩
    rw [hu, hconc_count, hach_count] at hadd
    zify [show 1 ≤ n by omega, show 1 ≤ 2 * n by omega] at hadd ⊢; linarith
  have hchir_count :
      {P | IsBoundedSquare (4 * n) P ∧ ¬ IsAchiralBoundedSquare n P}.ncard =
        (if n % 3 = 0 then
          if n % 2 = 1 then 4 * n * (n - 3) / 3 else 4 * n ^ 2 / 3
        else 0) + (if n % 15 = 0 then 32 * n else 0) := by
    have hadd := Set.ncard_union_eq
      (s := {P | IsAchiralBoundedSquare n P})
      (t := {P | IsBoundedSquare (4 * n) P ∧ ¬ IsAchiralBoundedSquare n P})
      (Set.disjoint_left.mpr fun P h1 h2 => h2.2 h1)
      hAfin (hBfin.subset fun _ h => h.1)
    have hu : {P | IsAchiralBoundedSquare n P} ∪
        {P | IsBoundedSquare (4 * n) P ∧ ¬ IsAchiralBoundedSquare n P} =
        {P | IsBoundedSquare (4 * n) P} := by
      ext P; simp only [Set.mem_union, Set.mem_ofPred]
      exact ⟨fun h => h.elim (fun ha => ha.1) fun hb => hb.1,
        fun hb => by by_cases ha : IsAchiralBoundedSquare n P <;> tauto⟩
    rw [hu, hach_count] at hadd
    have htot := oeis_a402844 n hn; unfold a402844 at htot
    omega
  have hchir_iff :
      (∃ P : Finset ℂ, IsBoundedSquare (4 * n) P ∧ ¬ IsAchiralBoundedSquare n P) ↔
        3 ∣ n ∧ 6 ≤ n := by
    have hne : (∃ P, IsBoundedSquare (4 * n) P ∧ ¬ IsAchiralBoundedSquare n P) ↔
        0 < {P | IsBoundedSquare (4 * n) P ∧ ¬ IsAchiralBoundedSquare n P}.ncard :=
      ⟨fun ⟨P, hP⟩ => (Set.ncard_pos (hBfin.subset fun _ h => h.1)).mpr ⟨P, hP⟩,
       fun hp => (Set.ncard_pos (hBfin.subset fun _ h => h.1)).mp hp⟩
    rw [hne, hchir_count]
    refine ⟨fun hp => ?_, ?_⟩
    · by_cases h3 : n % 3 = 0
      · refine ⟨Nat.dvd_of_mod_eq_zero h3, ?_⟩
        by_contra hlt; have : n = 3 := by omega
        subst this; simp at hp
      · have h15 : n % 15 ≠ 0 := by omega
        simp [h3, h15] at hp
    · rintro ⟨⟨q, rfl⟩, h6⟩
      have hq2 : 2 ≤ q := by omega
      rw [if_pos (by omega : (3 * q) % 3 = 0)]
      by_cases h2 : (3 * q) % 2 = 1
      · rw [if_pos h2]
        have hpos' : 0 < 4 * (3 * q) * (3 * q - 3) / 3 := Nat.div_pos
          (by calc 3 ≤ 4 * 6 * 3 := by norm_num
                _ ≤ 4 * (3 * q) * (3 * q - 3) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 4 h6) (by omega)) (by norm_num)
        exact add_pos_of_pos_of_nonneg hpos' (Nat.zero_le _)
      · rw [if_neg h2]
        have hpos' : 0 < 4 * (3 * q) ^ 2 / 3 := Nat.div_pos
          (by calc 3 ≤ 4 * 6 ^ 2 := by norm_num
                _ ≤ 4 * (3 * q) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h6 2))
          (by norm_num)
        exact add_pos_of_pos_of_nonneg hpos' (Nat.zero_le _)
  have hd3 : ∀ m : ℕ, 1 ≤ m →
      (a402844 (m + 90) : ℤ) - 3 * (a402844 (m + 60) : ℤ) +
        3 * (a402844 (m + 30) : ℤ) - (a402844 m : ℤ) = 324000 := fun m hm => by
    have f0 := oeis_a402844 m hm
    have f1 := oeis_a402844 (m + 30) (by omega)
    have f2 := oeis_a402844 (m + 60) (by omega)
    have f3 := oeis_a402844 (m + 90) (by omega)
    have m3 : ∀ k : ℕ, (m + 30 * k) % 3 = m % 3 := fun k => by omega
    have m2 : ∀ k : ℕ, (m + 30 * k) % 2 = m % 2 := fun k => by omega
    have m15 : ∀ k : ℕ, (m + 30 * k) % 15 = m % 15 := fun k => by omega
    rw [f0, f1, f2, f3]
    simp only [show (m + 30) % 3 = m % 3 by omega, show (m + 60) % 3 = m % 3 by omega,
      show (m + 90) % 3 = m % 3 by omega, show (m + 30) % 2 = m % 2 by omega,
      show (m + 60) % 2 = m % 2 by omega, show (m + 90) % 2 = m % 2 by omega,
      show (m + 30) % 15 = m % 15 by omega, show (m + 60) % 15 = m % 15 by omega,
      show (m + 90) % 15 = m % 15 by omega]
    have hc_diff : ∀ x : ℕ, x % 3 = 0 → 3 ≤ x →
        ((4 * x * (x - 3) / 3 : ℕ) : ℤ) * 3 = 4 * (x : ℤ) * ((x : ℤ) - 3) ∧
        ((4 * x ^ 2 / 3 : ℕ) : ℤ) * 3 = 4 * (x : ℤ) ^ 2 := fun x hx3 hx => by
      obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hx3
      have h1 : 4 * (3 * q) * (3 * q - 3) = 3 * (4 * q * (3 * q - 3)) := by ring1
      have h2 : 4 * (3 * q) ^ 2 = 3 * (12 * q ^ 2) := by ring1
      rw [h1, h2, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.mul_div_cancel_left _ (by norm_num)]
      refine ⟨?_, by push_cast; ring1⟩
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hx]; push_cast; ring1
    have hmain : ∀ x : ℕ, 1 ≤ x → ((x ^ 2 * (2 * x - 1) : ℕ) : ℤ) =
        (x : ℤ) ^ 2 * (2 * (x : ℤ) - 1) := fun x hx => by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * x)]; push_cast; rfl
    split_ifs with h3 h2 h15
    all_goals
      push_cast [hmain m hm, hmain (m + 30) (by omega), hmain (m + 60) (by omega),
        hmain (m + 90) (by omega)]
    · have ⟨c0, _⟩ := hc_diff m h3 (by omega)
      have ⟨c1, _⟩ := hc_diff (m + 30) (by omega) (by omega)
      have ⟨c2, _⟩ := hc_diff (m + 60) (by omega) (by omega)
      have ⟨c3, _⟩ := hc_diff (m + 90) (by omega) (by omega)
      push_cast at c0 c1 c2 c3 ⊢; linarith
    · have ⟨c0, _⟩ := hc_diff m h3 (by omega)
      have ⟨c1, _⟩ := hc_diff (m + 30) (by omega) (by omega)
      have ⟨c2, _⟩ := hc_diff (m + 60) (by omega) (by omega)
      have ⟨c3, _⟩ := hc_diff (m + 90) (by omega) (by omega)
      push_cast at c0 c1 c2 c3 ⊢; linarith
    · have ⟨_, c0⟩ := hc_diff m h3 (by omega)
      have ⟨_, c1⟩ := hc_diff (m + 30) (by omega) (by omega)
      have ⟨_, c2⟩ := hc_diff (m + 60) (by omega) (by omega)
      have ⟨_, c3⟩ := hc_diff (m + 90) (by omega) (by omega)
      push_cast at c0 c1 c2 c3 ⊢; linarith
    · have ⟨_, c0⟩ := hc_diff m h3 (by omega)
      have ⟨_, c1⟩ := hc_diff (m + 30) (by omega) (by omega)
      have ⟨_, c2⟩ := hc_diff (m + 60) (by omega) (by omega)
      have ⟨_, c3⟩ := hc_diff (m + 90) (by omega) (by omega)
      push_cast at c0 c1 c2 c3 ⊢; linarith
    · omega
    · ring1
  exact ⟨hconc_count, hoff_count, hach_count, hchir_count, hchir_iff, hd3 n hn,
    by have a := hd3 n hn; have b := hd3 (n + 30) (by omega)
       rw [show n + 30 + 90 = n + 120 by omega, show n + 30 + 60 = n + 90 by omega,
         show n + 30 + 30 = n + 60 by omega] at b; linarith⟩

/-- **Theorem 6 (Extended Chord-Line Squares and Hidden Heptagonal Jump).** For every `n ≥ 1`, the
number `extendedSquareCount n` of squares formed by the full extended side and diagonal lines of a
regular `4n`-gon is the exact degree-3, period-105 quasi-polynomial with `+ 8 * n * (n - 3)` at
`3 ∣ n`, `+ 72 * n` at `15 ∣ n`, and `+ 24 * n` at `21 ∣ n`, and constant third period-105
difference `55566000`. -/
theorem extendedSquareCount_eq (n : ℕ) (hn : 1 ≤ n) :
    extendedSquareCount n =
      n * (2 * n - 1) * (4 * n - 3) +
        (if n % 3 = 0 then 8 * n * (n - 3) else 0) +
        (if n % 15 = 0 then 72 * n else 0) +
        (if n % 21 = 0 then 24 * n else 0) ∧
    (extendedSquareCount (n + 315) : ℤ) - 3 * (extendedSquareCount (n + 210) : ℤ) +
      3 * (extendedSquareCount (n + 105) : ℤ) - (extendedSquareCount n : ℤ) = 55566000 := by
  have hform : ∀ m : ℕ, 1 ≤ m → extendedSquareCount m =
      m * (2 * m - 1) * (4 * m - 3) +
        (if m % 3 = 0 then 8 * m * (m - 3) else 0) +
        (if m % 15 = 0 then 72 * m else 0) +
        (if m % 21 = 0 then 24 * m else 0) := fun m hm => by
    unfold extendedSquareCount
    rw [square_count_bridge hm (fun _ => True) (fun _ _ _ => trivial) _
      (bounded_square_set_eq hm).2]
    have hfin : ∀ P : (Fin 4 → ℕ) → Prop,
        (∀ d, P d → IsSquareSupportTuple m d) → {d | P d}.Finite := fun P hP =>
      (Fintype.piFinset fun _ : Fin 4 => range (4 * m)).finite_toSet.subset
        fun d hd => by simp [((hP d hd).1 _).2.1]
    let S1 := {d | IsOrthogonalTuple m d}
    let S2 := {d | IsTrigonalTuple m d}
    let S3 := {d | IsPentInDiskTuple m d}
    let S4 := {d | IsPentExtTuple m d}
    let S5 := {d | IsHeptExtTuple m d}
    have hu : {d | IsSquareSupportTuple m d ∧ True} = (((S1 ∪ S2) ∪ S3) ∪ S4) ∪ S5 := by
      ext d; simp only [S1, S2, S3, S4, S5, Set.mem_ofPred, Set.mem_union, and_true,
        (four_cosine_vanishing_classification m hm d).1]; tauto
    have cl := fun d => (four_cosine_vanishing_classification m hm d).1
    have f1 := hfin _ fun d h => (cl d).mpr (Or.inl h)
    have f2 := hfin _ fun d h => (cl d).mpr (Or.inr (Or.inl h))
    have f3 := hfin _ fun d h => (cl d).mpr (Or.inr (Or.inr (Or.inl h)))
    have f4 := hfin _ fun d h => (cl d).mpr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have f5 := hfin _ fun d h => (cl d).mpr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    have dj := five_families_disjoint hm
    rw [hu,
      Set.ncard_union_eq (Set.disjoint_right.mpr fun d h5 h => by
        rcases h with ((h1 | h2) | h3) | h4
        · exact (dj d).2.2.2.1 ⟨h1, h5⟩
        · exact (dj d).2.2.2.2.2.2.1 ⟨h2, h5⟩
        · exact (dj d).2.2.2.2.2.2.2.2.1 ⟨h3, h5⟩
        · exact (dj d).2.2.2.2.2.2.2.2.2 ⟨h4, h5⟩)
        ((((f1.union f2).union f3).union f4)) f5,
      Set.ncard_union_eq (Set.disjoint_right.mpr fun d h4 h => by
        rcases h with (h1 | h2) | h3
        · exact (dj d).2.2.1 ⟨h1, h4⟩
        · exact (dj d).2.2.2.2.2.1 ⟨h2, h4⟩
        · exact (dj d).2.2.2.2.2.2.2.1 ⟨h3, h4⟩)
        (((f1.union f2).union f3)) f4,
      Set.ncard_union_eq (Set.disjoint_right.mpr fun d h3 h => by
        rcases h with h1 | h2
        · exact (dj d).2.1 ⟨h1, h3⟩
        · exact (dj d).2.2.2.2.1 ⟨h2, h3⟩) (f1.union f2) f3,
      Set.ncard_union_eq (s := S1) (t := S2)
        (Set.disjoint_left.mpr fun d h1 h2 => (dj d).1 ⟨h1, h2⟩) f1 f2]
    have ⟨_, _, _, co⟩ := orthogonal_ncard hm
    have ⟨ct, _, cp1, cp2, ch⟩ := trigonal_sporadic_ncard hm
    dsimp only [S1, S2, S3, S4, S5]; rw [co, ct, cp1, cp2, ch]
    split_ifs <;> ring1
  refine ⟨hform n hn, ?_⟩
  rw [hform n hn, hform (n + 105) (by omega), hform (n + 210) (by omega),
    hform (n + 315) (by omega)]
  simp only [show (n + 105) % 3 = n % 3 by omega, show (n + 210) % 3 = n % 3 by omega,
    show (n + 315) % 3 = n % 3 by omega, show (n + 105) % 15 = n % 15 by omega,
    show (n + 210) % 15 = n % 15 by omega, show (n + 315) % 15 = n % 15 by omega,
    show (n + 105) % 21 = n % 21 by omega, show (n + 210) % 21 = n % 21 by omega,
    show (n + 315) % 21 = n % 21 by omega]
  have hlead : ∀ x : ℕ, 1 ≤ x → ((x * (2 * x - 1) * (4 * x - 3) : ℕ) : ℤ) =
      (x : ℤ) * (2 * (x : ℤ) - 1) * (4 * (x : ℤ) - 3) := fun x hx => by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * x),
      Nat.cast_sub (by omega : 3 ≤ 4 * x)]; push_cast; rfl
  have htr : ∀ x : ℕ, 3 ≤ x → ((8 * x * (x - 3) : ℕ) : ℤ) = 8 * (x : ℤ) * ((x : ℤ) - 3) :=
    fun x hx => by rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hx]; push_cast; rfl
  by_cases h3 : n % 3 = 0
  · have hn3 : 3 ≤ n := by omega
    simp only [if_pos h3]; split_ifs <;>
      (push_cast [hlead n hn, hlead (n + 105) (by omega), hlead (n + 210) (by omega),
        hlead (n + 315) (by omega), htr n hn3, htr (n + 105) (by omega),
        htr (n + 210) (by omega), htr (n + 315) (by omega)]; ring1)
  · simp only [if_neg h3, if_neg (by omega : ¬ n % 15 = 0), if_neg (by omega : ¬ n % 21 = 0),
      add_zero]
    push_cast [hlead n hn, hlead (n + 105) (by omega), hlead (n + 210) (by omega),
      hlead (n + 315) (by omega)]; ring1

/-- **Theorem 7 (Bounded and Extended Rectangles in All Regular Polygons).** For every odd `m`,
no rectangle is formed even by the extended side and diagonal lines of a regular `m`-gon; for
every `k ≥ 1`, the regular `2k`-gon contains precisely `k ^ 3 * (k ^ 2 - 1) / 24` chord-bounded
rectangles and `(if k % 2 = 0 then k * (k - 1) ^ 2 * (k ^ 2 - 2 * k + 2) else k ^ 2 * (k - 1) ^ 2 *
(k - 2)) / 4` extended-line rectangles. -/
theorem boundedRectangleCount_eq :
    (∀ k : ℕ, boundedRectangleCount (2 * k + 1) = 0 ∧ extendedRectangleCount (2 * k + 1) = 0) ∧
    (∀ k : ℕ, 1 ≤ k →
      boundedRectangleCount (2 * k) = k ^ 3 * (k ^ 2 - 1) / 24 ∧
      extendedRectangleCount (2 * k) =
        (if k % 2 = 0 then k * (k - 1) ^ 2 * (k ^ 2 - 2 * k + 2) / 4
         else k ^ 2 * (k - 1) ^ 2 * (k - 2) / 4)) := by
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · have hno : ∀ P : Finset ℂ, ¬ IsExtendedRectangle (2 * k + 1) P :=
      fun P ⟨c, u, a, b, ha, hb, hu, _, he⟩ => by
        obtain ⟨k', _, h, _⟩ := rect_to_support_data ha hb hu he; omega
    have he0 : {P : Finset ℂ | IsExtendedRectangle (2 * k + 1) P} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr hno
    have hb0 : {P : Finset ℂ | IsBoundedRectangle (2 * k + 1) P} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun P ⟨c, u, a, b, ha, hb, hu, hP, he⟩ =>
        hno P ⟨c, u, a, b, ha, hb, hu, hP, fun r hr => by
          obtain ⟨i, j, hij, hs⟩ := he r hr
          exact ⟨i, j, hij, hs.trans (segment_sub_line _ i j)⟩⟩
    exact ⟨by simp [boundedRectangleCount, hb0], by simp [extendedRectangleCount, he0]⟩
  · have ⟨hext_s, hin_s⟩ := rect_support_ncard hk
    have hb4 := four_to_one_rect_count hk (InRectDisk k)
      (fun d s hd j => by simpa [add_right_comm] using hd (j + s))
      {P | IsBoundedRectangle (2 * k) P}
      (Set.ext fun P => by
        simp only [Set.mem_ofPred]
        refine ⟨fun hb => ?_, by
          rintro ⟨t₀, d, hd, hdisk, rfl⟩
          exact (rectFromTuple_props hk t₀ hd).2.1.mpr hdisk⟩
        have he : IsExtendedRectangle (2 * k) P := by
          obtain ⟨c, u, a, b, ha, hb', hu, hP, hseg⟩ := hb
          exact ⟨c, u, a, b, ha, hb', hu, hP, fun r hr => by
            obtain ⟨i, j, hij, hs⟩ := hseg r hr
            exact ⟨i, j, hij, hs.trans (segment_sub_line _ i j)⟩⟩
        obtain ⟨t₀, d, hd, rfl⟩ := (ext_rect_eq_image hk P).mp he
        exact ⟨t₀, d, hd, (rectFromTuple_props hk t₀ hd).2.1.mp hb, rfl⟩)
    have he4 := four_to_one_rect_count hk (fun _ => True) (fun _ _ _ => trivial)
      {P | IsExtendedRectangle (2 * k) P}
      (Set.ext fun P => by simpa using ext_rect_eq_image hk P)
    refine ⟨?_, ?_⟩
    · unfold boundedRectangleCount
      have h24 : 24 * {P | IsBoundedRectangle (2 * k) P}.ncard = k ^ 3 * (k ^ 2 - 1) := by
        calc 24 * {P | IsBoundedRectangle (2 * k) P}.ncard
            = 6 * (4 * {P | IsBoundedRectangle (2 * k) P}.ncard) := by ring1
          _ = k * (12 * ({d | IsRectSupportTuple k 0 d ∧ InRectDisk k d}.ncard +
              {d | IsRectSupportTuple k 1 d ∧ InRectDisk k d}.ncard)) := by rw [hb4]; ring1
          _ = k ^ 3 * (k ^ 2 - 1) := by rw [hin_s]; ring1
      rw [← h24, Nat.mul_div_cancel_left _ (by norm_num)]
    · unfold extendedRectangleCount
      have h4 : 4 * {P | IsExtendedRectangle (2 * k) P}.ncard =
          (if k % 2 = 0 then k * (k - 1) ^ 2 * (k ^ 2 - 2 * k + 2)
           else k ^ 2 * (k - 1) ^ 2 * (k - 2)) := by
        rw [he4]; simp only [and_true]
        rw [show 2 * k * ({d | IsRectSupportTuple k 0 d}.ncard +
            {d | IsRectSupportTuple k 1 d}.ncard) =
          k * (2 * ({d | IsRectSupportTuple k 0 d}.ncard +
            {d | IsRectSupportTuple k 1 d}.ncard)) by ring1, hext_s]
        split_ifs <;> ring1
      split_ifs with hke
      · rw [if_pos hke] at h4; rw [← h4, Nat.mul_div_cancel_left _ (by norm_num)]
      · rw [if_neg hke] at h4; rw [← h4, Nat.mul_div_cancel_left _ (by norm_num)]

end

end OeisA402844

end
