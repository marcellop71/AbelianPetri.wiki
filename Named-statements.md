# The named statements

These six propositions are what the theorem still rests on. Eight more are now proved, among them
[divisible degrees](Results#div), [flat subsheaves](Results#flat),
[Prop. 2.1](Results#lmstab) and [stable extensions](Results#ext). Each is stated in Lean for given
$`(X, L, n)`$; closed over the setting of the theorem it is a single proposition, published as a CA
open point (`OpenPoints.lean`).

## Constructions

<a id="can"></a>

### Named statement (The canonical map, on the curve)

The restriction $`E_{C,A}|_C`$ has a nonzero map to a line bundle $`N`$ on $`C`$ with
$`N \otimes A \cong L|_C`$. This gives the canonical map $`E_{C,A} \to i_*(A^\vee \otimes K_C)`$
([below](Results#can)).

> **Named statement**, not yet proved.
>
> CA: `OpenCanonicalQuotientOnCurve`: `9H3VW8aREAJRhdXEPbpChxoUofSmZRvAZeZVxjGYs87q` (open)

<details><summary>Lean: <code>AbelianPetri.CanonicalQuotientOnCurve</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/37f0deed6e3801d5d47dc3ec59529d17f8c9a237/AbelianPetri/CanonicalMapProof.lean#L489">CanonicalMapProof.lean:489</a>)</summary>

```lean
def CanonicalQuotientOnCurve (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s →
    ∃ (N : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
      (hN : Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property N)
      (hM : Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
        ((Scheme.Modules.pullback (curveι L t)).obj L)),
      (Stacks.SheafOfModules.picardClass _ _ N hN :
          Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) +
          divisorClass (curveOf X L t) D =
        (Stacks.SheafOfModules.picardClass _ _ _ hM :
          Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) ∧
      ∃ ψ : (Scheme.Modules.pullback (curveι L t)).obj (lmE _ s) ⟶ N, ψ ≠ 0
```

</details>

## Big theorems

<a id="bog"></a>

### Named statement (Bogomolov's inequality)

$`\lambda(F) \ge 0`$ for every $`\mu_H`$-semistable $`F`$ (p. 14).

> **Named statement**, not yet proved.
>
> CA: `OpenBogomolovSemistable`: `HUqL5fQXrazqWaDEbMgaW1nMCJq7bDEqaVDXSUAuFJv4` (open)

<details><summary>Lean: <code>AbelianPetri.BogomolovSemistable</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/37f0deed6e3801d5d47dc3ec59529d17f8c9a237/AbelianPetri/NoLineBundle.lean#L96">NoLineBundle.lean:96</a>)</summary>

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

<details><summary>Lean: <code>AbelianPetri.MukaiKernelHomogeneous</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/37f0deed6e3801d5d47dc3ec59529d17f8c9a237/AbelianPetri/Homogeneous.lean#L55">Homogeneous.lean:55</a>)</summary>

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

<details><summary>Lean: <code>AbelianPetri.Prop314</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/37f0deed6e3801d5d47dc3ec59529d17f8c9a237/AbelianPetri/HomFromKernels.lean#L71">HomFromKernels.lean:71</a>)</summary>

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

<a id="p315"></a>

### Named statement (Prop. 3.15)

For $`K`$ canonical, given the stable extensions, every nonzero $`\varphi`$ with homogeneous unipotent kernel is
$`e \circ \mathrm{can}`$ for a nonzero endomorphism $`e`$ of $`E`$.

> **Named statement**, not yet proved.
>
> CA: `OpenProp315`: `82rLAicrKKYC1mQ9TKAZvS4myGAKfkh9BYPZww6q5bnj` (open)

<details><summary>Lean: <code>AbelianPetri.Prop315</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/37f0deed6e3801d5d47dc3ec59529d17f8c9a237/AbelianPetri/HomFromKernels.lean#L97">HomFromKernels.lean:97</a>)</summary>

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

<details><summary>Lean: <code>AbelianPetri.InfinitesimalCriterion</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/37f0deed6e3801d5d47dc3ec59529d17f8c9a237/AbelianPetri/GenericPetri.lean#L113">GenericPetri.lean:113</a>)</summary>

```lean
def InfinitesimalCriterion (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ) : Prop :=
  HomIsOneOnEverySmoothCurve X L n → GenericPetriBasePointFree X L n
```

</details>

---
*Generated from [AbelianPetri@37f0deed](https://github.com/marcellop71/AbelianPetri/tree/37f0deed6e3801d5d47dc3ec59529d17f8c9a237) by `wiki/build.py`. Do not edit here: edit `wiki/pages/` in the repository.*
