# The argument, from the theorem down

Part 1 is chapter 2 of the thesis, part 2 chapter 3. Each step names the statements it uses;
those not proved yet are on [Named statements](Named-statements), the general results on
[Results](Results).

## Part 1: no line bundles with negative Brill–Noether number

<a id="part1"></a>

### Theorem (Part 1, Cor. 2.2)

Let $`C \in |L|`$ be smooth. Then $`C`$ has genus $`n+1`$, and for $`r \ge 1`$ there is no line bundle
$`A`$ on $`C`$ with $`h^0(A) = r+1`$ and $`\deg A = d`$ when $`\rho(n+1, r, d) < -r(r+2)`$.

Bogomolov's inequality for the stable Lazarsfeld–Mukai sheaf of $`A`$ gives $`\rho \ge -r(r+2)`$.

> **Proved from** [Adjunction](Results#r-adj), [Prop. 2.1, the Lazarsfeld–Mukai sheaf is stable](The-argument#lmstab), [Bogomolov for stable sheaves](The-argument#bogomolov).
>
> CA: `part1_of`: `CpVJQiphfzPFoMS15PAwrTVrvPABHk7X4ePfZzmCYbCx` (proved)

<details><summary>Lean: <code>AbelianPetri.part1_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41/AbelianPetri/NoLineBundle.lean#L130">NoLineBundle.lean:130</a>)</summary>

```lean
theorem part1_of (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) (hn : 2 ≤ n)
    (hAdj : Adjunction X L n) (hBPR : BasePointRemoval) (hLM : LazarsfeldMukaiStable X L n)
    (hBog : Bogomolov X L) (hχ : chi X L = n) :
    ∀ t : Γ(L, ⊤), t ≠ 0 → Smooth (curveOf X L t) →
      IsSmoothCurveOfGenus X L t (n + 1) ∧
      ∀ r d : ℕ, 1 ≤ r → rho (n + 1) r d < -(r * (r + 2)) →
        NoLineBundle' (curveOf X L t) r d
```

</details>

<a id="lmstab"></a>

### Theorem (Prop. 2.1, the Lazarsfeld–Mukai sheaf is stable)

For $`A`$ base point free on a smooth $`C \in |L|`$ there are $`h = h^0(A)`$ sections of $`A`$ for which
the evaluation $`\mathcal{O}_X^{h} \to i_*A`$ is surjective and its kernel $`E^\vee_{C,A}`$ is
$`\mu_H`$-stable, of rank $`h`$, with $`c_1 \cdot H = -2n`$ and $`\chi = n - \deg A`$.

The argument is the dual of the thesis's and avoids homogeneous sheaves.

> **Proved from** the named statements [Degrees are divisible](Named-statements#degdiv); [The Lazarsfeld–Mukai kernel](The-argument#lmkernel), [No flat subsheaf](The-argument#noflat).
>
> CA: `LazarsfeldMukaiStable`: `HBLGdrnzJKETcbVPKiehzaJPHp1cshkamugx6LyJxn9k` (definition); `lazarsfeldMukaiStable_of`: `7uZUHS2sGD3mXLbPBCEaYuiSgC3a3kwXWJqzsEVdGp6o` (proved)

<details><summary>Lean: <code>AbelianPetri.LazarsfeldMukaiStable</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41/AbelianPetri/NoLineBundle.lean#L76">NoLineBundle.lean:76</a>)</summary>

```lean
def LazarsfeldMukaiStable : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsBasePointFree (curveOf X L t) D →
    ∃ s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections,
      Epi (evalMap _ s) ∧
      IsMuStable X L (lmDual _ s) ∧
      rk X (lmDual _ s) = h0 (curveOf X L t) D ∧
      degH X L (lmDual _ s) = -(2 * n : ℤ) ∧
      chi X (lmDual _ s) = n - divDeg D
```

</details>
<details><summary>Lean: <code>AbelianPetri.lazarsfeldMukaiStable_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41/AbelianPetri/LMStability.lean#L98">LMStability.lean:98</a>)</summary>

```lean
theorem lazarsfeldMukaiStable_of {X : Over (Spec (.of ℂ))} [IsIntegral X.left]
    {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}
    (hχ : chi X L = n) (hdiv : DegreeDivisible X L) (hcon : LMConstruction X L n)
    (hflat : LMNoFlatSubsheaf X L) : LazarsfeldMukaiStable X L n
```

</details>

<a id="lmkernel"></a>

### Theorem (The Lazarsfeld–Mukai kernel)

$`E^\vee_{C,A}`$ is coherent and torsion free, of rank $`h = h^0(A)`$, with $`c_1 \cdot H = -2n`$ and
$`\chi = n - \deg A`$.

Rank, $`c_1 \cdot H`$ and $`\chi`$ are additive on

```math
0 \to E^\vee_{C,A} \to \mathcal{O}_X^h \to i_*A \to 0,
```

with $`(h, 0, 0)`$ on $`\mathcal{O}_X^h`$ and $`(0, 2n, \deg A - n)`$ on $`i_*A`$; $`E^\vee_{C,A}`$ is
torsion free as a subsheaf of $`\mathcal{O}_X^h`$.

> **Proved from** the named statements [Euler characteristic of the structure sheaf](Named-statements#chi); [Global generation by a basis (Costruzione, p. 8)](Results#gen).
>
> CA: `LMConstruction`: `HBLGdrnzJKETcbVPKiehzaJPHp1cshkamugx6LyJxn9k` (definition); `lmConstruction_of`: `AshGSd1Tv3uWEFbT61bbRtiwY4WFPTuLEYuPnebasR6m` (proved)

<details><summary>Lean: <code>AbelianPetri.LMConstruction</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41/AbelianPetri/LMStability.lean#L44">LMStability.lean:44</a>)</summary>

```lean
def LMConstruction : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsBasePointFree (curveOf X L t) D →
    ∃ s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections,
      IsLMData L t D s ∧
      (lmDual _ s).IsCoherent ∧
      Stacks.AlgebraicGeometry.ReflexiveModules.IsTorsionFree (lmDual _ s) ∧
      0 < h0 (curveOf X L t) D ∧
      rk X (lmDual _ s) = h0 (curveOf X L t) D ∧
      degH X L (lmDual _ s) = -(2 * n : ℤ) ∧
      chi X (lmDual _ s) = n - divDeg D
```

</details>
<details><summary>Lean: <code>AbelianPetri.lmConstruction_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41/AbelianPetri/LMKernel.lean#L84">LMKernel.lean:84</a>)</summary>

```lean
theorem lmConstruction_of (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hO : ChiStructureZero X) (hχ : chi X L = n) (hG : LMGeneration X L) :
    LMConstruction X L n
```

</details>

<a id="noflat"></a>

### Lemma (No flat subsheaf)

A nonzero subsheaf of $`E^\vee_{C,A}`$ has $`c_1 \cdot H < 0`$.

> **Proved from** the named statements [Flat subsheaves of trivial sheaves](Named-statements#flat); [Trivial sheaves are semistable](Results#r-trivial).
>
> CA: `LMNoFlatSubsheaf`: `C1p8qNSUM9JZzbMfVUYhGjVLsJMYripXPrmQsyLnaTJa` (definition); `lmNoFlatSubsheaf_of`: `J2PPhuHz1XNPhLipiTfvvKQcP3JtQRGF7ANW7DVQegJp` (proved)

<details><summary>Lean: <code>AbelianPetri.LMNoFlatSubsheaf</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41/AbelianPetri/LMStability.lean#L61">LMStability.lean:61</a>)</summary>

```lean
def LMNoFlatSubsheaf : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsLMData L t D s → (lmDual _ s).IsCoherent →
    ∀ (G : X.left.Modules) (ι : G ⟶ lmDual _ s), Mono ι → G.IsCoherent → 0 < rk X G →
      degH X L G < 0
```

</details>
<details><summary>Lean: <code>AbelianPetri.lmNoFlatSubsheaf_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41/AbelianPetri/NoFlat.lean#L114">NoFlat.lean:114</a>)</summary>

```lean
theorem lmNoFlatSubsheaf_of {X : Over (Spec (.of ℂ))} [IsIntegral X.left]
    {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L] (hpos : 0 < chi X L)
    (hT : TrivialSemistable X L) (hF : FlatInTrivial X L) (hH : H0Detects X)
    (hK : KernelToCurve X L) (hS : SameRankSubsheaf X L) : LMNoFlatSubsheaf X L
```

</details>

<a id="bogomolov"></a>

### Lemma (Bogomolov for stable sheaves)

$`\lambda(F) \ge 0`$ for $`\mu_H`$-stable $`F`$, from the semistable form.

> **Proved from** the named statements [Bogomolov's inequality](Named-statements#bog).
>
> CA: `Bogomolov`: `C1p8qNSUM9JZzbMfVUYhGjVLsJMYripXPrmQsyLnaTJa` (definition); `bogomolov_of_semistable`: `2wNyA595r4rwrHW69DQPWGEy3wYkhJzjUBJ5GAEdD5Yu` (proved)

<details><summary>Lean: <code>AbelianPetri.Bogomolov</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41/AbelianPetri/NoLineBundle.lean#L92">NoLineBundle.lean:92</a>)</summary>

```lean
def Bogomolov : Prop :=
  ∀ F : X.left.Modules, IsMuStable X L F → 0 ≤ lam X L F
```

</details>
<details><summary>Lean: <code>AbelianPetri.bogomolov_of_semistable</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41/AbelianPetri/NoLineBundle.lean#L106">NoLineBundle.lean:106</a>)</summary>

```lean
theorem bogomolov_of_semistable {X : Over (Spec (.of ℂ))} [IsIntegral X.left]
    {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]
    (h : BogomolovSemistable X L) : Bogomolov X L
```

</details>

## Part 2: the Petri map on the generic curve

<a id="part2"></a>

### Theorem (Part 2, Prop. 3.2)

If the Petri map is injective for every base-point-free $`A`$ with $`h^0(A) \ge 2`$ and
$`\deg A < g - 1`$ on the generic $`C \in |L|`$, then on the generic $`C`$ it is injective for every
$`A`$ of degree $`d \ne g - 1`$.

Remove base points; for $`d > g - 1`$ pass to $`K_C \otimes A^\vee`$ first (a symmetry the thesis
does not state).

> **Proved from** [The base case on the generic curve](The-argument#genericpetri).
>
> CA: `part2_of`: `EM2Cjvs2hYxke9ouzjeLzDMx3rvFB5YsqrsQqeRGFaEN` (proved)

<details><summary>Lean: <code>AbelianPetri.part2_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41/AbelianPetri/GenericPetri.lean#L129">GenericPetri.lean:129</a>)</summary>

```lean
theorem part2_of (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ)
    (hBPR : BasePointRemoval) (hfin : RRSpaceFinite) (hbase : GenericPetriBasePointFree X L n) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧
      ∀ r d : ℕ, 1 ≤ r → d ≠ n → PetriCondition' (curveOf X L t) r d)
```

</details>

<a id="genericpetri"></a>

### Theorem (The base case on the generic curve)

On the generic $`C \in |L|`$ the Petri map is injective for every base-point-free $`A`$ with
$`h^0(A) \ge 2`$ and $`\deg A < g - 1`$, given that
$`\hom(E_{C,A}, i_*(A^\vee \otimes K_C)) = 1`$ on every smooth $`C`$.

> **Proved from** the named statements [The infinitesimal criterion](Named-statements#inf); [One homomorphism to the curve](The-argument#homone).
>
> CA: `GenericPetriBasePointFree`: `4NoqPdGLXf1z3wHFFoe4oPWJvCZR6kpRDvZSPK1RNGzA` (definition); `genericPetri_of`: `CWjaJptAwEiB8rtkprj6UhdshyfPTq96Wyu8avH2bPwC` (proved)

<details><summary>Lean: <code>AbelianPetri.GenericPetriBasePointFree</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41/AbelianPetri/GenericPetri.lean#L44">GenericPetri.lean:44</a>)</summary>

```lean
def GenericPetriBasePointFree (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ) : Prop :=
  Generically X L n (fun t =>
    IsSmoothCurveOfGenus X L t (n + 1) ∧
    ∀ [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
      [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
      (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
      IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
      2 ≤ h0 (curveOf X L t) D → divDeg D < n → Function.Injective (petriMap (curveOf X L t) D K))
```

</details>
<details><summary>Lean: <code>AbelianPetri.genericPetri_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41/AbelianPetri/GenericPetri.lean#L117">GenericPetri.lean:117</a>)</summary>

```lean
theorem genericPetri_of {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}
    (h1 : InfinitesimalCriterion X L n) (h3 : HomIsOne X L n) :
    GenericPetriBasePointFree X L n
```

</details>

<a id="homone"></a>

### Theorem (One homomorphism to the curve)

On every smooth $`C \in |L|`$, for $`A`$ base point free with $`h^0(A) \ge 2`$ and $`\deg A < g - 1`$:
$`\hom(E_{C,A}, i_*(A^\vee \otimes K_C)) = 1`$.

> **Proved from** the named statements [Degrees are divisible](Named-statements#degdiv), [Prop. 2.1 for $`E`$](Named-statements#lmstable), [Bogomolov's inequality](Named-statements#bog), [The image on the curve](Named-statements#image), [Mukai, homogeneous kernels](Named-statements#mukai); [Adjunction](Results#r-adj), [Elementary modification](The-argument#elem), [Homomorphisms from homogeneous kernels](The-argument#homkernels).
>
> CA: `HomIsOne`: `4NoqPdGLXf1z3wHFFoe4oPWJvCZR6kpRDvZSPK1RNGzA` (definition); `homIsOne_of`: `4VQ3xsCHeCz5SWZ5V8W7JQpPRPrGQsrM9QeZDhvgcJxk` (proved)

<details><summary>Lean: <code>AbelianPetri.HomIsOne</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41/AbelianPetri/GenericPetri.lean#L105">GenericPetri.lean:105</a>)</summary>

```lean
def HomIsOne (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ) : Prop :=
  HomIsOneOnEverySmoothCurve X L n
```

</details>
<details><summary>Lean: <code>AbelianPetri.homIsOne_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41/AbelianPetri/Homogeneous.lean#L104">Homogeneous.lean:104</a>)</summary>

```lean
theorem homIsOne_of (hdim : topologicalKrullDim X.left = 2) (hAdj : Adjunction X L n) (hχn : chi X L = n) (hn : 2 ≤ n)
    (hdiv : DegreeDivisible X L)
    (hE : LMStableE X L n) (hK : ElementaryKernel X L n) (hBog : BogomolovSemistable X L)
    (hImg : ImageOnCurve X L) (hM : MukaiKernelHomogeneous X L)
    (hH : HomFromHomogeneousKernels X L) : HomIsOne X L n
```

</details>

<a id="prop31"></a>

### Proposition (Prop. 3.1)

Every nonzero $`\varphi : E_{C,A} \to i_*(A^\vee \otimes K_C)`$ is surjective.

> **Proved from** the named statements [Degrees are divisible](Named-statements#degdiv), [Prop. 2.1 for $`E`$](Named-statements#lmstable), [Bogomolov's inequality](Named-statements#bog), [The image on the curve](Named-statements#image); [Elementary modification](The-argument#elem).
>
> CA: `prop_3_1`: `XbqmyLStZyL9E2cH3ZnjZQFxNmLAH2eWx3X7cehRk5k` (proved)

<details><summary>Lean: <code>AbelianPetri.prop_3_1</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41/AbelianPetri/LMBundleMaps.lean#L102">LMBundleMaps.lean:102</a>)</summary>

```lean
theorem prop_3_1 (hdiv : DegreeDivisible X L) (hχ : 0 < chi X L)
    (hE : LMStableE X L n) (hK : ElementaryKernel X L n) (hBog : BogomolovSemistable X L)
    (hImg : ImageOnCurve X L)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (hg : genus (curveOf X L t) = n + 1)
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : φ ≠ 0) : Epi φ
```

</details>

<a id="prop33"></a>

### Proposition (Prop. 3.3)

The kernel of every nonzero $`\varphi : E_{C,A} \to i_*(A^\vee \otimes K_C)`$ is homogeneous.

> **Proved from** the named statements [Degrees are divisible](Named-statements#degdiv), [Prop. 2.1 for $`E`$](Named-statements#lmstable), [Bogomolov's inequality](Named-statements#bog), [The image on the curve](Named-statements#image), [Mukai, homogeneous kernels](Named-statements#mukai); [Elementary modification](The-argument#elem).
>
> CA: `prop_3_3`: `4K4ewRtvkZktSgMwz7juW2yEq5xdyRZmckHrokSpQxut` (proved)

<details><summary>Lean: <code>AbelianPetri.prop_3_3</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41/AbelianPetri/Homogeneous.lean#L82">Homogeneous.lean:82</a>)</summary>

```lean
theorem prop_3_3 (hdiv : DegreeDivisible X L) (hχ : 0 < chi X L)
    (hE : LMStableE X L n) (hK : ElementaryKernel X L n) (hBog : BogomolovSemistable X L)
    (hImg : ImageOnCurve X L) (hM : MukaiKernelHomogeneous X L)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (hg : genus (curveOf X L t) = n + 1)
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : φ ≠ 0) :
    IsHomogeneous X (kernel φ)
```

</details>

<a id="homkernels"></a>

### Proposition (Homomorphisms from homogeneous kernels)

If the kernels of the nonzero $`\varphi`$ are homogeneous, then
$`\hom(E_{C,A}, i_*(A^\vee \otimes K_C)) = 1`$.

> **Proved from** the named statements [Prop. 2.1 for $`E`$](Named-statements#lmstable), [The canonical map](Named-statements#can), [Prop. 3.14](Named-statements#p314), [Prop. 3.15, stable extensions](Named-statements#ext), [Prop. 3.15](Named-statements#p315), [Counting homomorphisms](Named-statements#count); [Stable sheaves are simple](Results#r-simple).
>
> CA: `HomFromHomogeneousKernels`: `6BEbuna1Vgby3nasWdrhi1B8sLyq1cMCQWSJjzAXsZyW` (definition); `homFromHomogeneousKernels_of`: `C7M69xmmsWa74oQQTjEgHgjAWj45dazW2VUMfowomGJx` (proved)

<details><summary>Lean: <code>AbelianPetri.HomFromHomogeneousKernels</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41/AbelianPetri/Homogeneous.lean#L68">Homogeneous.lean:68</a>)</summary>

```lean
def HomFromHomogeneousKernels : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    2 ≤ h0 (curveOf X L t) D → IsLMData L t D s → 0 < chi X (lmE _ s) →
    (∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), φ ≠ 0 → IsHomogeneous X (kernel φ)) →
    homTwist L t D K s = 1
```

</details>
<details><summary>Lean: <code>AbelianPetri.homFromHomogeneousKernels_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41/AbelianPetri/HomFromKernels.lean#L130">HomFromKernels.lean:130</a>)</summary>

```lean
theorem homFromHomogeneousKernels_of {n : ℕ} (hE : LMStableE X L n)
    (hcan : CanonicalMap X L) (h314 : Prop314 X L) (hext : ExtensionStable X L)
    (h315 : Prop315 X L) (hsimple : StableIsSimple X L) (hcount : HomCount X L) :
    HomFromHomogeneousKernels X L
```

</details>

<a id="elem"></a>

### Lemma (Elementary modification)

The kernel of a surjection $`E_{C,A} \to i_*A'`$ is torsion free, of the rank of $`E_{C,A}`$, with
$`c_1 \cdot H`$ lowered by $`2\chi(L)`$ and $`\chi`$ by $`\deg A' - n`$.

> **Proved from** the named statements [Euler characteristic of the structure sheaf](Named-statements#chi), [Prop. 2.1 for $`E`$](Named-statements#lmstable).
>
> CA: `ElementaryKernel`: `HBLGdrnzJKETcbVPKiehzaJPHp1cshkamugx6LyJxn9k` (definition); `elementaryKernel_of`: `DXMqWJxNApFQM3DJpMf7snngS6YTY6bmT6pEuJhmgEA2` (proved)

<details><summary>Lean: <code>AbelianPetri.ElementaryKernel</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41/AbelianPetri/LMBundleMaps.lean#L58">LMBundleMaps.lean:58</a>)</summary>

```lean
def ElementaryKernel : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D D' : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsBasePointFree (curveOf X L t) D → IsLMData L t D s →
    ∀ φ : lmE _ s ⟶ pushedLineBundle L t D', Epi φ →
      (kernel φ).IsCoherent ∧
      Stacks.AlgebraicGeometry.ReflexiveModules.IsTorsionFree (kernel φ) ∧
      rk X (kernel φ) = rk X (lmE _ s) ∧
      degH X L (kernel φ) = degH X L (lmE _ s) - 2 * chi X L ∧
      chi X (kernel φ) = chi X (lmE _ s) - (divDeg D' - n)
```

</details>
<details><summary>Lean: <code>AbelianPetri.elementaryKernel_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41/AbelianPetri/ElementaryModification.lean#L64">ElementaryModification.lean:64</a>)</summary>

```lean
theorem elementaryKernel_of (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hO : ChiStructureZero X) (hχ : chi X L = n) (hE : LMStableE X L n) :
    ElementaryKernel X L n
```

</details>

---
*Generated from [AbelianPetri@c75b8081](https://github.com/marcellop71/AbelianPetri/tree/c75b808130a344b9a3fd0f4c570b4bf7d8e75e41) by `wiki/build.py`. Do not edit here: edit `wiki/pages/` in the repository.*
