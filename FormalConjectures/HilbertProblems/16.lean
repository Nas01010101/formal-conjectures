/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Hilbert's Sixteenth Problem

One of the problems on Hilbert's list of 1900. Hilbert's sixteenth problem consists of two
related parts concerning real algebraic curves and planar polynomial differential equations.

**Part 1 (Topology of real algebraic plane curves):**
For a smooth real projective plane curve of degree $n \ge 1$ defined by a homogeneous polynomial
$F(X, Y, Z) \in \mathbb{R}[X, Y, Z]$, Harnack's curve theorem (1876) bounds the number of connected
components in $\mathbb{R}P^2$ by $\frac{(n - 1)(n - 2)}{2} + 1$, and this bound is sharp for every
$n \ge 1$. Hilbert asked for the classification of all possible mutual positions (isotopy types) of
these ovals in $\mathbb{R}P^2$.

**Part 2 (Limit cycles of planar polynomial vector fields):**
For a planar polynomial differential system
$$\dot{x} = P(x, y), \qquad \dot{y} = Q(x, y)$$
with $P, Q \in \mathbb{R}[x, y]$ of total degree at most $n$, a *limit cycle* is an isolated
periodic orbit. While Ilyashenko (1991) and Écalle (1992) independently proved that every fixed
polynomial vector field has only finitely many limit cycles, the uniform finiteness problem
(whether there exists a bound $H(n) < \infty$ depending only on the degree $n$) remains open for
every $n \ge 2$. It is known that $H(1) = 0$, $H(2) \ge 4$ (Chen–Wang 1979, Shi 1979), and
$H(n) = \Omega(n^2 \log n)$ (Christopher–Lloyd 1995).

*References:*
- [Wikipedia: Hilbert's sixteenth problem](https://en.wikipedia.org/wiki/Hilbert%27s_sixteenth_problem)
- [Wikipedia: Harnack's curve theorem](https://en.wikipedia.org/wiki/Harnack%27s_curve_theorem)
- [Wikipedia: Limit cycle](https://en.wikipedia.org/wiki/Limit_cycle)
- [Harnack 1876] A. Harnack, *Ueber die Vieltheiligkeit der ebenen algebraischen Curven*,
  Math. Ann. 10 (1876), 189–198. https://doi.org/10.1007/BF01445175
- [Ilyashenko 2002] Yu. Ilyashenko, *Centennial history of Hilbert's 16th problem*,
  Bull. Amer. Math. Soc. (N.S.) 39 (2002), no. 3, 301–354.
- [Ilyashenko 2008] Yu. Ilyashenko, *Some open problems in real and complex dynamical systems*,
  Nonlinearity / Jpn. J. Math. 3 (2008). https://doi.org/10.1007/s11537-008-0832-6
- [arXiv:2411.09594](https://arxiv.org/abs/2411.09594)
- [Chen–Wang 1979] L. S. Chen and M. S. Wang, *The relative position, and the number, of limit
  cycles of a quadratic differential system*, Acta Math. Sinica 22 (1979), 751–758.
- [Shi 1979] S. L. Shi, *A concrete example of the existence of four limit cycles for plane
  quadratic systems*, Sci. Sinica 23 (1980), 153–158.
- [Christopher–Lloyd 1995] C. J. Christopher and N. G. Lloyd, *Polynomial systems: a lower bound
  for the Hilbert numbers*, Proc. R. Soc. Lond. A 450 (1995), 219–224.
-/

@[expose] public section

namespace Hilbert16

open MvPolynomial

/- ### Part 1: Real Projective Plane Algebraic Curves -/

/-- Antipodal equivalence relation on the unit sphere $S^2 \subset \mathbb{R}^3$. -/
def antipodalSetoid : Setoid (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  r x y := (x : EuclideanSpace ℝ (Fin 3)) = y ∨ (x : EuclideanSpace ℝ (Fin 3)) = -y
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr (neg_eq_iff_eq_neg.mp h.symm))
      trans := fun h₁ h₂ => by
        rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
        · exact Or.inl (h₁.trans h₂)
        · exact Or.inr (h₁.trans h₂)
        · exact Or.inr (h₁.trans (congrArg Neg.neg h₂))
        · exact Or.inl (h₁.trans (by rw [h₂, neg_neg])) }

/-- The real projective plane $\mathbb{R}P^2$, modeled as the antipodal quotient of the unit sphere
$S^2 \subset \mathbb{R}^3$ equipped with the quotient topology. -/
abbrev RealProjPlane : Type := Quotient antipodalSetoid

/-- The real zero locus in $\mathbb{R}P^2$ of a polynomial $F \in \mathbb{R}[X_0, X_1, X_2]$.
For homogeneous $F$, vanishing is invariant under negation so membership is determined by any
representative on $S^2$. -/
def realCurve (F : MvPolynomial (Fin 3) ℝ) : Set RealProjPlane :=
  {p | ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    Quotient.mk antipodalSetoid x = p → F.eval x.1 = 0}

/-- A homogeneous polynomial $F \in \mathbb{R}[X_0, X_1, X_2]$ of degree $n$ defines a smooth
projective plane curve over $\mathbb{R}$ when $F \neq 0$ and its complex gradient does not vanish
at any nonzero point of its complex zero locus in $\mathbb{C}^3 \setminus \{0\}$. -/
def IsSmoothProjectiveCurve (F : MvPolynomial (Fin 3) ℝ) (n : ℕ) : Prop :=
  F.IsHomogeneous n ∧ F ≠ 0 ∧
    ∀ w : Fin 3 → ℂ, w ≠ 0 → (MvPolynomial.map (algebraMap ℝ ℂ) F).eval w = 0 →
      ∃ i : Fin 3, (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap ℝ ℂ) F)).eval w ≠ 0

/-- For a homogeneous polynomial $F$, a point $[x] \in \mathbb{R}P^2$ lies on `realCurve F` if
and only if $F(x) = 0$. -/
@[category API, AMS 14]
theorem mem_realCurve_iff {F : MvPolynomial (Fin 3) ℝ} {n : ℕ} (hF : F.IsHomogeneous n)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Quotient.mk antipodalSetoid x ∈ realCurve F ↔ F.eval x.1 = 0 := by
  constructor
  · intro h
    exact h x rfl
  · intro hx y hy
    rcases Quotient.exact hy with h | h
    · exact h ▸ hx
    · have hneg : (y : Fin 3 → ℝ) = (-1 : ℝ) • (x : Fin 3 → ℝ) := by
        ext i; simp [h]
      rw [hneg, hF.eval_smul, hx, mul_zero]

/-- The projective line $X_0 = 0$ is a smooth projective curve of degree $1$. -/
@[category test, AMS 14]
theorem isSmoothProjectiveCurve_line :
    IsSmoothProjectiveCurve (X 0 : MvPolynomial (Fin 3) ℝ) 1 := by
  refine ⟨isHomogeneous_X ℝ (0 : Fin 3), X_ne_zero 0, fun w _ _ => ⟨0, ?_⟩⟩
  simp

/-- The projective conic $X_0^2 + X_1^2 - X_2^2 = 0$ is a smooth projective curve of degree $2$. -/
@[category test, AMS 14]
theorem isSmoothProjectiveCurve_conic :
    IsSmoothProjectiveCurve
      ((X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2 : MvPolynomial (Fin 3) ℝ)) 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : (X (0 : Fin 3) ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X ℝ (0 : Fin 3)).pow 2
    have h1 : (X (1 : Fin 3) ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X ℝ (1 : Fin 3)).pow 2
    have h2 : (X (2 : Fin 3) ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X ℝ (2 : Fin 3)).pow 2
    exact (h0.add h1).sub h2
  · intro h
    have h0 := congrArg (MvPolynomial.eval ![1, 0, 0]) h
    norm_num at h0
  · intro w hw _
    by_contra hall
    push Not at hall
    apply hw
    ext i
    fin_cases i
    · have := hall 0; simp at this; exact this
    · have := hall 1; simp at this; exact this
    · have := hall 2; simp at this; exact this

/-- **Harnack's curve theorem (1876)** (Hilbert's 16th problem, Part 1): every smooth real
projective plane curve of degree $n \ge 1$ has finitely many connected components in
$\mathbb{R}P^2$, at most $\frac{(n - 1)(n - 2)}{2} + 1$. -/
@[category research solved, AMS 14]
theorem harnack_curve_theorem {n : ℕ} (hn : 1 ≤ n) (F : MvPolynomial (Fin 3) ℝ)
    (hF : IsSmoothProjectiveCurve F n) :
    Finite (ConnectedComponents (realCurve F)) ∧
      Nat.card (ConnectedComponents (realCurve F)) ≤ (n - 1) * (n - 2) / 2 + 1 := by
  sorry

/-- **Sharpness of Harnack's bound (M-curves, Harnack 1876)**: for every degree $n \ge 1$, there
exists a smooth real projective plane curve of degree $n$ with exactly
$\frac{(n - 1)(n - 2)}{2} + 1$ connected components in $\mathbb{R}P^2$. -/
@[category research solved, AMS 14]
theorem harnack_curve_theorem.variants.sharp {n : ℕ} (hn : 1 ≤ n) :
    ∃ F : MvPolynomial (Fin 3) ℝ, IsSmoothProjectiveCurve F n ∧
      Finite (ConnectedComponents (realCurve F)) ∧
      Nat.card (ConnectedComponents (realCurve F)) = (n - 1) * (n - 2) / 2 + 1 := by
  sorry

/- ### Part 2: Limit Cycles of Planar Polynomial Vector Fields -/

/-- Evaluate a planar polynomial vector field $(P, Q) \in \mathbb{R}[x, y]^2$ at a point
$(x, y) \in \mathbb{R}^2$. -/
noncomputable def evalVec (P Q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (P.eval ![p.1, p.2], Q.eval ![p.1, p.2])

/-- A subset $\Gamma \subseteq \mathbb{R}^2$ is a periodic orbit (closed trajectory) of the
planar polynomial vector field $(P, Q)$ if it is the image of a non-constant periodic solution
$\gamma : \mathbb{R} \to \mathbb{R}^2$ of $\dot{\gamma}(t) = (P(\gamma(t)), Q(\gamma(t)))$
with positive period $T > 0$. -/
def IsPeriodicOrbit (P Q : MvPolynomial (Fin 2) ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧
    (∀ t, HasDerivAt γ (evalVec P Q (γ t)) t) ∧
    (∀ t, γ (t + T) = γ t) ∧
    (∃ t₁ t₂, γ t₁ ≠ γ t₂) ∧
    Set.range γ = Γ

/-- A subset $\Gamma \subseteq \mathbb{R}^2$ is a *limit cycle* of $(P, Q)$ if it is a periodic
orbit that is isolated in the sense that it admits an open neighborhood $U \supseteq \Gamma$
disjoint from every other periodic orbit of $(P, Q)$. -/
def IsLimitCycle (P Q : MvPolynomial (Fin 2) ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit P Q Γ ∧
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Γ ⊆ U ∧
      ∀ Γ', IsPeriodicOrbit P Q Γ' → Γ' ≠ Γ → Disjoint Γ' U

/-- The set of all limit cycles of the planar polynomial vector field $(P, Q)$. -/
def limitCycles (P Q : MvPolynomial (Fin 2) ℝ) : Set (Set (ℝ × ℝ)) :=
  {Γ | IsLimitCycle P Q Γ}

/-- A polynomial in two variables of total degree at most $1$ is an affine linear function. -/
@[category API, AMS 34 37]
theorem eval_affine_of_totalDegree_le_one {P : MvPolynomial (Fin 2) ℝ} (hP : P.totalDegree ≤ 1)
    (x y : ℝ × ℝ) (ε : ℝ) :
    P.eval ![x.1 + ε * (y.1 - x.1), x.2 + ε * (y.2 - x.2)] =
      P.eval ![x.1, x.2] + ε * (P.eval ![y.1, y.2] - P.eval ![x.1, x.2]) := by
  have hlin : ∀ m ∈ P.support,
      (∏ i : Fin 2, (![x.1 + ε * (y.1 - x.1), x.2 + ε * (y.2 - x.2)] : Fin 2 → ℝ) i ^ m i) =
        (∏ i : Fin 2, (![x.1, x.2] : Fin 2 → ℝ) i ^ m i) +
          ε * ((∏ i : Fin 2, (![y.1, y.2] : Fin 2 → ℝ) i ^ m i) -
               (∏ i : Fin 2, (![x.1, x.2] : Fin 2 → ℝ) i ^ m i)) := by
    intro m hm
    have hdeg : m 0 + m 1 ≤ 1 := by
      have h1 := MvPolynomial.le_totalDegree hm
      simp [Finsupp.sum_fintype, Fin.sum_univ_two] at h1
      omega
    have h01 : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
    rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp [Fin.prod_univ_two, h0, h1]
  simp only [MvPolynomial.eval_eq']
  calc ∑ d ∈ P.support, P.coeff d *
          ∏ i : Fin 2, (![x.1 + ε * (y.1 - x.1), x.2 + ε * (y.2 - x.2)] : Fin 2 → ℝ) i ^ d i
      = ∑ d ∈ P.support, P.coeff d *
          ((∏ i : Fin 2, (![x.1, x.2] : Fin 2 → ℝ) i ^ d i) +
            ε * ((∏ i : Fin 2, (![y.1, y.2] : Fin 2 → ℝ) i ^ d i) -
                 (∏ i : Fin 2, (![x.1, x.2] : Fin 2 → ℝ) i ^ d i))) :=
        Finset.sum_congr rfl fun d hd => by rw [hlin d hd]
    _ = _ := by
        simp only [mul_add, mul_sub, mul_left_comm _ ε, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Every affine planar polynomial vector field (total degree at most $1$) is affine linear on
$\mathbb{R}^2$. -/
@[category API, AMS 34 37]
theorem evalVec_affine_of_totalDegree_le_one {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ 1) (hQ : Q.totalDegree ≤ 1) (x y : ℝ × ℝ) (ε : ℝ) :
    evalVec P Q (x + ε • (y - x)) = evalVec P Q x + ε • (evalVec P Q y - evalVec P Q x) := by
  ext
  · exact eval_affine_of_totalDegree_le_one hP x y ε
  · exact eval_affine_of_totalDegree_le_one hQ x y ε

/-- A continuous $T$-periodic function on $\mathbb{R}$ attains a global maximum. -/
@[category API, AMS 26]
theorem exists_global_max_of_periodic {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : Continuous f) (hper : ∀ t, f (t + T) = f t) :
    ∃ t₀ : ℝ, ∀ t : ℝ, f t ≤ f t₀ := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT.le) hf.continuousOn
  refine ⟨t₀, fun t => ?_⟩
  have hshift : ∀ k : ℤ, f (t + (k : ℝ) * T) = f t := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have harg : t + ((↑n + 1 : ℤ) : ℝ) * T = (t + ((n : ℤ) : ℝ) * T) + T := by push_cast; ring
      rw [harg, hper, ih]
    | pred n ih =>
      have harg : t + ((-↑n - 1 : ℤ) : ℝ) * T + T = t + ((-↑n : ℤ) : ℝ) * T := by push_cast; ring
      rw [← hper, harg, ih]
  set k : ℤ := ⌊t / T⌋
  have hk_le : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
  have hk_lt : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
  have hmem : t + ((-k : ℤ) : ℝ) * T ∈ Set.Icc (0 : ℝ) T := by
    constructor <;> push_cast <;> linarith
  have hle : f (t + ((-k : ℤ) : ℝ) * T) ≤ f t₀ := ht₀ hmem
  rwa [hshift (-k)] at hle

/-- A non-constant continuous periodic curve $\gamma : \mathbb{R} \to \mathbb{R}^2$ admits a
coordinate linear functional $\varphi$, a global maximizer $t_0$, and a phase shift $c$ such that
$\varphi(\gamma(t_0 + c)) < \varphi(\gamma(t_0))$. -/
@[category API, AMS 34 37]
theorem exists_strict_max_coord_of_periodic {γ : ℝ → ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (hcont : Continuous γ) (hper : ∀ t, γ (t + T) = γ t) (hne : ∃ t₁ t₂, γ t₁ ≠ γ t₂) :
    ∃ (φ : ℝ × ℝ →ₗ[ℝ] ℝ) (t₀ c : ℝ),
      (∀ t, φ (γ t) ≤ φ (γ t₀)) ∧ φ (γ (t₀ + c)) < φ (γ t₀) := by
  obtain ⟨t₁, t₂, hne⟩ := hne
  have hcoord : ∃ φ : ℝ × ℝ →ₗ[ℝ] ℝ, φ (γ t₁) ≠ φ (γ t₂) := by
    by_cases h1 : (γ t₁).1 ≠ (γ t₂).1
    · exact ⟨LinearMap.fst ℝ ℝ ℝ, h1⟩
    · exact ⟨LinearMap.snd ℝ ℝ ℝ, fun h2 => hne (Prod.ext (not_not.mp h1) h2)⟩
  obtain ⟨φ, hφne⟩ := hcoord
  have hφcont : Continuous (fun t => φ (γ t)) :=
    (LinearMap.continuous_of_finiteDimensional φ).comp hcont
  obtain ⟨t₀, ht₀max⟩ := exists_global_max_of_periodic hT hφcont (fun t => by rw [hper t])
  by_cases h1 : φ (γ t₁) < φ (γ t₀)
  · exact ⟨φ, t₀, t₁ - t₀, ht₀max, by simpa using h1⟩
  · have h1eq : φ (γ t₁) = φ (γ t₀) := le_antisymm (ht₀max t₁) (not_lt.mp h1)
    have h2lt : φ (γ t₂) < φ (γ t₀) := lt_of_le_of_ne (ht₀max t₂) (h1eq ▸ hφne.symm)
    exact ⟨φ, t₀, t₂ - t₀, ht₀max, by simpa using h2lt⟩

/-- **Linear case of Hilbert's 16th problem ($H(1) = 0$)**: no planar affine-linear polynomial
vector field (total degree at most $1$) has a limit cycle, because any non-constant periodic orbit
$\gamma$ embeds in a continuous family of distinct periodic orbits
$\gamma_\varepsilon(t) = \gamma(t) + \varepsilon (\gamma(t + c) - \gamma(t))$. -/
@[category API, AMS 34 37]
theorem limitCycles_eq_empty_of_totalDegree_le_one {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ 1) (hQ : Q.totalDegree ≤ 1) :
    limitCycles P Q = ∅ := by
  ext Γ
  simp only [limitCycles, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨γ, T, hT, hderiv, hper, hne, rfl⟩, U, hUopen, hΓU, hisol⟩
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  obtain ⟨φ, t₀, c, ht₀max, hc⟩ := exists_strict_max_coord_of_periodic hT hcont hper hne
  let γe : ℝ → ℝ → ℝ × ℝ := fun ε t => γ t + ε • (γ (t + c) - γ t)
  have hlim_pt : ∀ s : ℝ, Filter.Tendsto (fun ε : ℝ => γe ε s) (nhds (0 : ℝ)) (nhds (γ s)) := by
    intro s
    have hcont_e : Continuous (fun ε : ℝ => γe ε s) := by fun_prop
    simpa [γe] using hcont_e.tendsto 0
  have hUmem : ∀ᶠ ε in nhds (0 : ℝ), γe ε t₀ ∈ U :=
    (hlim_pt t₀).eventually (hUopen.mem_nhds (hΓU ⟨t₀, rfl⟩))
  have hne_ev : ∀ᶠ ε in nhds (0 : ℝ), γe ε t₀ ≠ γe ε (t₀ + c) := by
    have hdiff : (γ t₀, γ (t₀ + c)) ∈ (Set.diagonal (ℝ × ℝ))ᶜ :=
      fun heq => (ne_of_gt hc) (congrArg φ heq)
    exact ((hlim_pt t₀).prodMk_nhds (hlim_pt (t₀ + c))).eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds hdiff)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp (hUmem.and hne_ev)
  let ε : ℝ := -(δ / 2)
  have hεneg : ε < 0 := by dsimp [ε]; linarith
  have hεdist : dist ε 0 < δ := by
    simp only [Real.dist_eq, sub_zero, ε, abs_neg, abs_of_pos (half_pos hδpos)]
    linarith
  obtain ⟨hγeU, hγene⟩ := hδ hεdist
  have hporb : IsPeriodicOrbit P Q (Set.range (γe ε)) := by
    refine ⟨γe ε, T, hT, fun t => ?_, fun t => ?_, ⟨t₀, t₀ + c, hγene⟩, rfl⟩
    · have h1 := hderiv t
      have h2 : HasDerivAt (fun s => γ (s + c)) (evalVec P Q (γ (t + c))) t :=
        (hderiv (t + c)).comp_add_const t c
      have hcomb := h1.fun_add ((h2.fun_sub h1).const_smul ε)
      simpa [γe, evalVec_affine_of_totalDegree_le_one hP hQ] using hcomb
    · simp only [γe, hper t, show t + T + c = (t + c) + T by ring, hper (t + c)]
  have hrange_ne : Set.range (γe ε) ≠ Set.range γ := by
    intro heq
    have hmem : γe ε t₀ ∈ Set.range γ := heq ▸ Set.mem_range_self t₀
    obtain ⟨s, hs⟩ := hmem
    have hgt : φ (γ t₀) < φ (γe ε t₀) := by
      simp only [γe, map_add, map_smul, map_sub, smul_eq_mul]; nlinarith
    linarith [ht₀max s, hs ▸ hgt]
  exact Set.disjoint_left.mp (hisol _ hporb hrange_ne) ⟨t₀, rfl⟩ hγeU

/-- **Degree-zero case ($H(0) = 0$)**: constant planar polynomial vector fields have no limit
cycles. -/
@[category test, AMS 34 37]
theorem limitCycles_eq_empty_of_totalDegree_zero {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree = 0) (hQ : Q.totalDegree = 0) :
    limitCycles P Q = ∅ :=
  limitCycles_eq_empty_of_totalDegree_le_one (hP ▸ Nat.zero_le 1) (hQ ▸ Nat.zero_le 1)

/-- The unit circle is a periodic orbit of the harmonic oscillator $\dot{x} = -y$, $\dot{y} = x$,
but not a limit cycle (every circle around the origin is periodic). -/
@[category test, AMS 34 37]
theorem harmonic_oscillator_periodic_not_limitCycle :
    IsPeriodicOrbit (-X 1) (X 0) (Set.range fun t : ℝ => (Real.cos t, Real.sin t)) ∧
      limitCycles (-X 1) (X 0) = ∅ := by
  constructor
  · refine ⟨fun t => (Real.cos t, Real.sin t), 2 * Real.pi, Real.two_pi_pos, fun t => ?_,
      fun t => ?_, ⟨0, Real.pi, ?_⟩, rfl⟩
    · simpa [evalVec] using (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
    · simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
    · intro h
      have := congrArg Prod.fst h
      norm_num at this
  · apply limitCycles_eq_empty_of_totalDegree_le_one
    · rw [totalDegree_neg]
      exact (totalDegree_X (R := ℝ) (1 : Fin 2)).le
    · exact (totalDegree_X (R := ℝ) (0 : Fin 2)).le

/-- **Hilbert's sixteenth problem (Part 2, uniform finiteness)**: does there exist, for every
degree $n$, a finite upper bound $H(n)$ on the number of limit cycles of every planar polynomial
vector field of degree at most $n$? -/
@[category research open, question, AMS 34 37]
theorem hilbert_16th_problem :
    ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ,
      P.totalDegree ≤ n → Q.totalDegree ≤ n →
      (limitCycles P Q).Finite ∧ (limitCycles P Q).ncard ≤ H := by
  sorry

/-- **Quadratic case of Hilbert's sixteenth problem**: even for degree $n = 2$, it remains open
whether there is a uniform finite upper bound $H(2)$ on the number of limit cycles of planar
quadratic polynomial vector fields. -/
@[category research open, question, AMS 34 37]
theorem hilbert_16th_problem.variants.quadratic :
    ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ,
      P.totalDegree ≤ 2 → Q.totalDegree ≤ 2 →
      (limitCycles P Q).Finite ∧ (limitCycles P Q).ncard ≤ H := by
  sorry

/-- **Ilyashenko–Écalle finiteness theorem (1991/1992)** (Dulac's theorem): every fixed planar
polynomial vector field has only finitely many limit cycles. -/
@[category research solved, AMS 34 37]
theorem ilyashenko_ecalle_finiteness (P Q : MvPolynomial (Fin 2) ℝ) :
    (limitCycles P Q).Finite := by
  sorry

/-- **Quadratic lower bound ($H(2) \ge 4$, Chen–Wang 1979, Shi 1979)**: there exists a planar
quadratic polynomial vector field with at least $4$ limit cycles. -/
@[category research solved, AMS 34 37]
theorem hilbert_16th_problem.variants.quadratic_lower_bound :
    ∃ P Q : MvPolynomial (Fin 2) ℝ,
      P.totalDegree ≤ 2 ∧ Q.totalDegree ≤ 2 ∧
      (limitCycles P Q).Finite ∧ 4 ≤ (limitCycles P Q).ncard := by
  sorry

/-- **Asymptotic lower bound ($H(n) = \Omega(n^2 \log n)$, Christopher–Lloyd 1995)**: there exists
a constant $c > 0$ such that for every degree $n \ge 2$, some planar polynomial vector field of
degree at most $n$ has at least $c n^2 \log n$ limit cycles. -/
@[category research solved, AMS 34 37]
theorem hilbert_16th_problem.variants.asymptotic_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ P Q : MvPolynomial (Fin 2) ℝ,
        P.totalDegree ≤ n ∧ Q.totalDegree ≤ n ∧
        (limitCycles P Q).Finite ∧
        c * (n : ℝ) ^ 2 * Real.log n ≤ ((limitCycles P Q).ncard : ℝ) := by
  sorry

end Hilbert16
