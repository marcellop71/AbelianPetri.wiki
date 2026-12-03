# The named statements

These eight propositions are what the theorem still rests on (five more are now proved, among them [flat subsheaves](Results#flat):
[global generation by a basis](Results#gen), [$`\chi(\mathcal{O}_X) = 0`$](Results#chi),
[the image on the curve](Results#image) and [the hom count](Results#count); and Prop. 2.1 follows from the first one, [below](Results#lmstab)). Each is stated in Lean for given
$`(X, L, n)`$; closed over the setting of the theorem it is a single proposition, published as a CA
open point (`OpenPoints.lean`).

## Standard results missing from the libraries

<a id="degdiv"></a>

### Named statement (Degrees are divisible)

For every coherent $`F`$: $`c_1(F) \cdot H \in 2\chi(H)\,\mathbb{Z}`$. This is
$`\mathrm{NS}(X) = \mathbb{Z}H`$, a hypothesis of the thesis; it needs determinants of coherent
sheaves.

> **Named statement**, not yet proved.
>
> CA: `OpenDegreeDivisible`: `ETWnFtJzczG3Lw16pQmfz2XQL16Nk9hSpBifxB6WdKM1` (open)

<details><summary>Lean: <code>AbelianPetri.DegreeDivisible</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/2c1247c71a26a1021c91faaf88567acbccf5319b/AbelianPetri/Stability.lean#L28">Stability.lean:28</a>)</summary>

```lean
def DegreeDivisible : Prop :=
  ∀ G : X.left.Modules, G.IsCoherent → 2 * chi X L ∣ degH X L G
```

</details>

## Constructions

<a id="can"></a>

### Named statement (The canonical map)

There is a nonzero surjection $`E_{C,A} \to i_*(A^\vee \otimes K_C)`$ (§3).

> **Named statement**, not yet proved.
>
> CA: `OpenCanonicalMap`: `GndjDM2jZPMAA6YVqE14VJbMR8EHuQ7oxJoNha3hTrYo` (open)

<details><summary>Lean: <code>AbelianPetri.CanonicalMap</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/2c1247c71a26a1021c91faaf88567acbccf5319b/AbelianPetri/HomFromKernels.lean#L60">HomFromKernels.lean:60</a>)</summary>

```lean
def CanonicalMap : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s →
    ∃ can : lmE _ s ⟶ pushedLineBundle L t (K - D), Epi can ∧ can ≠ 0
```

</details>

## Big theorems

<a id="bog"></a>

### Named statement (Bogomolov's inequality)

$`\lambda(F) \ge 0`$ for every $`\mu_H`$-semistable $`F`$ (p. 14).

> **Named statement**, not yet proved.
>
> CA: `OpenBogomolovSemistable`: `HUqL5fQXrazqWaDEbMgaW1nMCJq7bDEqaVDXSUAuFJv4` (open)

<details><summary>Lean: <code>AbelianPetri.BogomolovSemistable</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/2c1247c71a26a1021c91faaf88567acbccf5319b/AbelianPetri/NoLineBundle.lean#L96">NoLineBundle.lean:96</a>)</summary>

```lean
def BogomolovSemistable : Prop :=
  ∀ F : X.left.Modules, IsMuSemistable X L F → 0 ≤ lam X L F
```

</details>

<a id="mukai"></a>

### Named statement (Mukai, homogeneous kernels)

The kernel of a surjection $`E \to i_*(A^\vee \otimes K_C)`$ that is $`\mu_H`$-semistable, with
$`c_1 \cdot H = 0`$ and $`\chi = 0`$, is homogeneous (Mukai 4.6, 4.14).

> **Named statement**, not yet proved.
>
> CA: `OpenMukaiKernelHomogeneous`: `5KYqAWCZj8iiLqMKpF8injgiK4SFsL78aKkAxhhh4Y1t` (open)

<details><summary>Lean: <code>AbelianPetri.MukaiKernelHomogeneous</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/2c1247c71a26a1021c91faaf88567acbccf5319b/AbelianPetri/Homogeneous.lean#L55">Homogeneous.lean:55</a>)</summary>

```lean
def MukaiKernelHomogeneous : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsBasePointFree (curveOf X L t) D → IsLMData L t D s →
    ∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), Epi φ →
      IsMuSemistable X L (kernel φ) → degH X L (kernel φ) = 0 → chi X (kernel φ) = 0 →
      IsHomogeneous X (kernel φ)
```

</details>

## The thesis's own arguments

<a id="p314"></a>

### Named statement (Prop. 3.14)

For $`K`$ canonical: when $`\chi(E) \ne 0`$ and the kernels are homogeneous, the kernel of every
nonzero $`\varphi`$ is unipotent.

> **Named statement**, not yet proved.
>
> CA: `OpenProp314`: `2GhUzqMC9hYrUvetagiKXgpKKj2v67dcJbjHDcepjgjo` (open)

<details><summary>Lean: <code>AbelianPetri.Prop314</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/2c1247c71a26a1021c91faaf88567acbccf5319b/AbelianPetri/HomFromKernels.lean#L71">HomFromKernels.lean:71</a>)</summary>

```lean
def Prop314 : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s → chi X (lmE _ s) ≠ 0 →
    (∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), φ ≠ 0 → IsHomogeneous X (kernel φ)) →
    ∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), φ ≠ 0 → IsUnipotent (kernel φ)
```

</details>

<a id="ext"></a>

### Named statement (Prop. 3.15, stable extensions)

A non-split extension of $`E`$ by $`\mathcal{O}_X^m`$ splits off a trivial summand of smaller rank and
a $`\mu_H`$-stable part. See [Notes](Notes-on-the-thesis#stable-extensions).

> **Named statement**, not yet proved.
>
> CA: `OpenExtensionStable`: `2h8neUPkzUiumtdANS5iRdDMmViKM7QA6UXfMM92WXVJ` (open)

<details><summary>Lean: <code>AbelianPetri.ExtensionStable</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/2c1247c71a26a1021c91faaf88567acbccf5319b/AbelianPetri/HomFromKernels.lean#L83">HomFromKernels.lean:83</a>)</summary>

```lean
def ExtensionStable : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsBasePointFree (curveOf X L t) D → IsLMData L t D s → 0 < chi X (lmE _ s) →
    ∀ (m : ℕ) (F : X.left.Modules) (f : trivialSheaf X.left m ⟶ F) (g : F ⟶ lmE _ s)
      (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact →
      IsEmpty (ShortComplex.mk f g w).Splitting →
      ∃ k < m, ∃ F'' : X.left.Modules,
        Nonempty (F ≅ trivialSheaf X.left k ⊞ F'') ∧ IsMuStable X L F''
```

</details>

<a id="p315"></a>

### Named statement (Prop. 3.15)

For $`K`$ canonical, given the stable extensions, every nonzero $`\varphi`$ with homogeneous unipotent kernel is
$`e \circ \mathrm{can}`$ for a nonzero endomorphism $`e`$ of $`E`$.

> **Named statement**, not yet proved.
>
> CA: `OpenProp315`: `82rLAicrKKYC1mQ9TKAZvS4myGAKfkh9BYPZww6q5bnj` (open)

<details><summary>Lean: <code>AbelianPetri.Prop315</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/2c1247c71a26a1021c91faaf88567acbccf5319b/AbelianPetri/HomFromKernels.lean#L97">HomFromKernels.lean:97</a>)</summary>

```lean
def Prop315 : Prop :=
  ExtensionStable X L →
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s → 0 < chi X (lmE _ s) →
    ∀ can : lmE _ s ⟶ pushedLineBundle L t (K - D), Epi can →
    ∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), φ ≠ 0 →
      IsHomogeneous X (kernel φ) → IsUnipotent (kernel φ) →
      ∃ e : lmE _ s ⟶ lmE _ s, e ≠ 0 ∧ φ = e ≫ can
```

</details>

<a id="inf"></a>

### Named statement (The infinitesimal criterion)

If $`\hom(E_{C,A}, i_*(A^\vee \otimes K_C)) = 1`$ on every smooth $`C \in |L|`$, the Petri map is
injective on the generic one (Prop. 1.8 [Pareschi], Cor. 1.9, Lemma 1.10).

> **Named statement**, not yet proved.
>
> CA: `OpenInfinitesimalCriterion`: `9Y8R3hLr8onsh9ZyAPBV2yNDgfapZLKEGnpDygvPVZtC` (open)

<details><summary>Lean: <code>AbelianPetri.InfinitesimalCriterion</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/2c1247c71a26a1021c91faaf88567acbccf5319b/AbelianPetri/GenericPetri.lean#L113">GenericPetri.lean:113</a>)</summary>

```lean
def InfinitesimalCriterion (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ) : Prop :=
  HomIsOneOnEverySmoothCurve X L n → GenericPetriBasePointFree X L n
```

</details>

---
*Generated from [AbelianPetri@2c1247c7](https://github.com/marcellop71/AbelianPetri/tree/2c1247c71a26a1021c91faaf88567acbccf5319b) by `wiki/build.py`. Do not edit here: edit `wiki/pages/` in the repository.*
