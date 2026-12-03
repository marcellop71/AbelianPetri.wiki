# The named statements

These fourteen propositions are what the theorem still rests on. Each is stated in Lean for given
$`(X, L, n)`$; closed over the setting of the theorem it is a single proposition, published as a CA
open point (`OpenPoints.lean`).

## Standard results missing from the libraries

<a id="chi"></a>

### Named statement (Euler characteristic of the structure sheaf)

$`\chi(\mathcal{O}_X) = 0`$.

The libraries give $`h^1(\mathcal{O}_X) \le h^0(\Omega^1_X) = 2`$ and $`h^2(\mathcal{O}_X) = 1`$, so
$`\chi(\mathcal{O}_X) = 2 - h^1(\mathcal{O}_X) \ge 0`$; equality needs $`h^1(\mathcal{O}_X) = 2`$:
$`b_1 = 4`$, or the vanishing of the cohomology of nontrivial $`P \in \mathrm{Pic}^0 X`$, or
$`\chi([m]^*F) = m^4 \chi(F)`$.

> **Named statement**, not yet proved.
>
> CA: `OpenChiStructureZero`: `5DFxa48LkbpYD33aDHJ9xDLwWp5rFqBo3vHZh9HpMXwC` (open)

<details><summary>Lean: <code>AbelianPetri.ChiStructureZero</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/ffbf1ebed16a385c90a858fc7d5dfd774c47f142/AbelianPetri/Trivial.lean#L28">Trivial.lean:28</a>)</summary>

```lean
def ChiStructureZero (X : Over (Spec (.of ℂ))) : Prop :=
  chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0
```

</details>

<a id="degdiv"></a>

### Named statement (Degrees are divisible)

For every coherent $`F`$: $`c_1(F) \cdot H \in 2\chi(H)\,\mathbb{Z}`$. This is
$`\mathrm{NS}(X) = \mathbb{Z}H`$, a hypothesis of the thesis; it needs determinants of coherent
sheaves.

> **Named statement**, not yet proved.
>
> CA: `OpenDegreeDivisible`: `ETWnFtJzczG3Lw16pQmfz2XQL16Nk9hSpBifxB6WdKM1` (open)

<details><summary>Lean: <code>AbelianPetri.DegreeDivisible</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/ffbf1ebed16a385c90a858fc7d5dfd774c47f142/AbelianPetri/Stability.lean#L28">Stability.lean:28</a>)</summary>

```lean
def DegreeDivisible : Prop :=
  ∀ G : X.left.Modules, G.IsCoherent → 2 * chi X L ∣ degH X L G
```

</details>

<a id="flat"></a>

### Named statement (Flat subsheaves of trivial sheaves)

A subsheaf $`G \subseteq \mathcal{O}_X^m`$ with $`c_1(G) \cdot H = 0`$ lies in a trivial subsheaf
$`\mathcal{O}_X^k \subseteq \mathcal{O}_X^m`$ with $`k = \operatorname{rk} G`$.

> **Named statement**, not yet proved.
>
> CA: `OpenFlatInTrivial`: `DjC6ytQuwvEs6CAji8ZThQH79cyvtD53SGKGNhif2Qsq` (open)

<details><summary>Lean: <code>AbelianPetri.FlatInTrivial</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/ffbf1ebed16a385c90a858fc7d5dfd774c47f142/AbelianPetri/NoFlat.lean#L62">NoFlat.lean:62</a>)</summary>

```lean
def FlatInTrivial : Prop :=
  ∀ (m : ℕ) (G : X.left.Modules) (ι : G ⟶ trivialSheaf X.left m), Mono ι → G.IsCoherent →
    degH X L G = 0 →
    ∃ (k : ℕ) (j : trivialSheaf X.left k ⟶ trivialSheaf X.left m) (g : G ⟶ trivialSheaf X.left k),
      g ≫ j = ι ∧ k = rk X G
```

</details>

<a id="gen"></a>

### Named statement (Global generation by a basis)

For $`A = \mathcal{O}_C(D)`$ base point free on a smooth $`C \in |L|`$: $`h = h^0(A) > 0`$, and there
are $`h`$ sections of $`A`$ for which $`\mathcal{O}_X^h \to i_*A`$ is surjective with kernel
$`E^\vee_{C,A}`$ satisfying $`H^0(E^\vee_{C,A}) = 0`$ (Costruzione, p. 8: a basis of $`H^0(C, A)`$).

In progress: $`h^0(A) > 0`$ and the surjectivity are proved ([Results](Results#r-gen),
[Results](Results#r-evalepi)); left is $`H^0(E^\vee_{C,A}) = 0`$, i.e. that
$`H^0(\mathcal{O}_X^h) = \mathbb{C}^h \to H^0(A)`$ is injective on a basis.

> **Named statement**, not yet proved.
>
> CA: `OpenLMGeneration`: `35KzbdJxz9S1h8eLi778QWiivsqYcdh6YTBPyytZsM7s` (open)

<details><summary>Lean: <code>AbelianPetri.LMGeneration</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/ffbf1ebed16a385c90a858fc7d5dfd774c47f142/AbelianPetri/LMKernel.lean#L70">LMKernel.lean:70</a>)</summary>

```lean
def LMGeneration : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsBasePointFree (curveOf X L t) D →
    0 < h0 (curveOf X L t) D ∧
      ∃ s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections, IsLMData L t D s
```

</details>

<a id="count"></a>

### Named statement (Counting homomorphisms)

If every nonzero $`\varphi : E \to i_*(A^\vee \otimes K_C)`$ factors through the canonical map and
every nonzero endomorphism of $`E`$ is invertible, then $`\hom(E, i_*(A^\vee \otimes K_C)) = 1`$ (§3).

> **Named statement**, not yet proved.
>
> CA: `OpenHomCount`: `54E5yoXkQX7b2kBbJHHkHHvMaASfSAXH3tLt1K1gJZ9Y` (open)

<details><summary>Lean: <code>AbelianPetri.HomCount</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/ffbf1ebed16a385c90a858fc7d5dfd774c47f142/AbelianPetri/HomFromKernels.lean#L116">HomFromKernels.lean:116</a>)</summary>

```lean
def HomCount : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsLMData L t D s →
    ∀ can : lmE _ s ⟶ pushedLineBundle L t (K - D), can ≠ 0 →
    (∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), φ ≠ 0 → ∃ e, φ = e ≫ can) →
    (∀ e : lmE _ s ⟶ lmE _ s, e ≠ 0 → IsIso e) →
    homTwist L t D K s = 1
```

</details>

## Constructions

<a id="image"></a>

### Named statement (The image on the curve)

For a nonzero $`\varphi : E \to i_*(A^\vee \otimes K_C)`$ there are an effective $`P`$ and a surjection
$`E \to i_*(A^\vee \otimes K_C(-P))`$, and $`\varphi`$ is surjective when $`\deg P = 0`$ (Prop. 3.1).
As stated, the surjection is not tied to $`\varphi`$.

> **Named statement**, not yet proved.
>
> CA: `OpenImageOnCurve`: `BvEyNF3GVdTVrLfanXaFdZVV2ZUY5zRAiDj3KkgurHZE` (open)

<details><summary>Lean: <code>AbelianPetri.ImageOnCurve</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/ffbf1ebed16a385c90a858fc7d5dfd774c47f142/AbelianPetri/LMBundleMaps.lean#L88">LMBundleMaps.lean:88</a>)</summary>

```lean
def ImageOnCurve : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsBasePointFree (curveOf X L t) D → IsLMData L t D s →
    ∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), φ ≠ 0 →
    ∃ P, 0 ≤ P ∧ ∃ φ' : lmE _ s ⟶ pushedLineBundle L t (K - D - P), Epi φ' ∧
      (divDeg P = 0 → Epi φ)
```

</details>

<a id="can"></a>

### Named statement (The canonical map)

There is a nonzero surjection $`E_{C,A} \to i_*(A^\vee \otimes K_C)`$ (§3).

> **Named statement**, not yet proved.
>
> CA: `OpenCanonicalMap`: `GndjDM2jZPMAA6YVqE14VJbMR8EHuQ7oxJoNha3hTrYo` (open)

<details><summary>Lean: <code>AbelianPetri.CanonicalMap</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/ffbf1ebed16a385c90a858fc7d5dfd774c47f142/AbelianPetri/HomFromKernels.lean#L60">HomFromKernels.lean:60</a>)</summary>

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

<details><summary>Lean: <code>AbelianPetri.BogomolovSemistable</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/ffbf1ebed16a385c90a858fc7d5dfd774c47f142/AbelianPetri/NoLineBundle.lean#L96">NoLineBundle.lean:96</a>)</summary>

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

<details><summary>Lean: <code>AbelianPetri.MukaiKernelHomogeneous</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/ffbf1ebed16a385c90a858fc7d5dfd774c47f142/AbelianPetri/Homogeneous.lean#L55">Homogeneous.lean:55</a>)</summary>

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

<a id="lmstable"></a>

### Named statement (Prop. 2.1 for $`E`$)

$`E_{C,A}`$ is $`\mu_H`$-stable, with $`c_1 \cdot H = 2\chi(L)`$, rank $`h^0(A)`$ and
$`\chi = n - \deg A`$ (Prop. 2.1).

> **Named statement**, not yet proved.
>
> CA: `OpenLMStableE`: `A4tBrwDqgxaFcRbSdVWpLJJjzhBtTZUmLfkEEzzk5CTR` (open)

<details><summary>Lean: <code>AbelianPetri.LMStableE</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/ffbf1ebed16a385c90a858fc7d5dfd774c47f142/AbelianPetri/LMBundleMaps.lean#L48">LMBundleMaps.lean:48</a>)</summary>

```lean
def LMStableE : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsBasePointFree (curveOf X L t) D → IsLMData L t D s →
    IsMuStable X L (lmE _ s) ∧ degH X L (lmE _ s) = 2 * chi X L ∧
      rk X (lmE _ s) = h0 (curveOf X L t) D ∧ chi X (lmE _ s) = n - divDeg D
```

</details>

<a id="p314"></a>

### Named statement (Prop. 3.14)

When $`\chi(E) \ne 0`$ and the kernels are homogeneous, the kernel of every nonzero $`\varphi`$ is
unipotent.

> **Named statement**, not yet proved.
>
> CA: `OpenProp314`: `7eACJAR8zxwEFt6FppCosBpGM4UXrf8rMmmb1QGaso4A` (open)

<details><summary>Lean: <code>AbelianPetri.Prop314</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/ffbf1ebed16a385c90a858fc7d5dfd774c47f142/AbelianPetri/HomFromKernels.lean#L71">HomFromKernels.lean:71</a>)</summary>

```lean
def Prop314 : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsBasePointFree (curveOf X L t) D → IsLMData L t D s → chi X (lmE _ s) ≠ 0 →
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

<details><summary>Lean: <code>AbelianPetri.ExtensionStable</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/ffbf1ebed16a385c90a858fc7d5dfd774c47f142/AbelianPetri/HomFromKernels.lean#L82">HomFromKernels.lean:82</a>)</summary>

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

Given the stable extensions, every nonzero $`\varphi`$ with homogeneous unipotent kernel is
$`e \circ \mathrm{can}`$ for a nonzero endomorphism $`e`$ of $`E`$.

> **Named statement**, not yet proved.
>
> CA: `OpenProp315`: `BgdbtKsqAHy6D7qCgJmj5QEHTF4Y7Ag1yECnhNN3ae7c` (open)

<details><summary>Lean: <code>AbelianPetri.Prop315</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/ffbf1ebed16a385c90a858fc7d5dfd774c47f142/AbelianPetri/HomFromKernels.lean#L96">HomFromKernels.lean:96</a>)</summary>

```lean
def Prop315 : Prop :=
  ExtensionStable X L →
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsBasePointFree (curveOf X L t) D → IsLMData L t D s → 0 < chi X (lmE _ s) →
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

<details><summary>Lean: <code>AbelianPetri.InfinitesimalCriterion</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/ffbf1ebed16a385c90a858fc7d5dfd774c47f142/AbelianPetri/GenericPetri.lean#L113">GenericPetri.lean:113</a>)</summary>

```lean
def InfinitesimalCriterion (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ) : Prop :=
  HomIsOneOnEverySmoothCurve X L n → GenericPetriBasePointFree X L n
```

</details>

---
*Generated from [AbelianPetri@ffbf1ebe](https://github.com/marcellop71/AbelianPetri/tree/ffbf1ebed16a385c90a858fc7d5dfd774c47f142) by `wiki/build.py`. Do not edit here: edit `wiki/pages/` in the repository.*
