# The named statements

These three propositions are what the theorem still rests on. Twelve more are now proved or no
longer needed, among them [Bogomolov's inequality](Results#bog), [divisible degrees](Results#div), [flat subsheaves](Results#flat),
[Prop. 2.1](Results#lmstab), [stable extensions](Results#ext) and
[Prop. 3.15](Results#p315), whose new proof makes Mukai's theorem and Prop. 3.14 unnecessary.
Each is stated in Lean for given $`(X, L, n)`$; closed over the setting of the theorem it is a
single proposition, published as a CA open point (`OpenPoints.lean`).

## A construction

<a id="cs"></a>

### Named statement (The canonical sequence)

For $`K`$ canonical, the map $`\iota \colon H^0(A)^\vee \otimes \mathcal{O}_X \to E_{C,A}`$ dual to
$`E^\vee \subset H^0(A) \otimes \mathcal{O}_X`$, which is injective ([proved](Results#cs)), has cokernel
$`i_*N`$ for a line bundle $`N`$ on $`C`$ with $`N \otimes A \cong L|_C`$; classically
$`\mathcal{E}xt^1(i_*A, \mathcal{O}_X) \cong i_*(A^\vee \otimes K_C)`$ (p. 8, §3). Then
$`0 \to \mathcal{O}_X^h \to E_{C,A} \to i_*(A^\vee \otimes K_C) \to 0`$ is exact.

> **Named statement**, not yet proved.
>
> CA: `OpenCokernelOnCurve`: `BErxECd1XUEGBJ4ZhDA9VbBDgFCwgjBWNMBvpR3AgszW` (open)

<details><summary>Lean: <code>AbelianPetri.CokernelOnCurve</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/2083d5ef3044fb5e97c09cacbdf96edcba8f73dd/AbelianPetri/CanonicalSequenceProof.lean#L305">CanonicalSequenceProof.lean:305</a>)</summary>

```lean
def CokernelOnCurve (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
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
      Nonempty (cokernel (lmIota _ s) ≅ (Scheme.Modules.pushforward (curveι L t)).obj N)
```

</details>

## A standard result missing from the libraries

<a id="chiend"></a>

### Named statement (Riemann–Roch for $`\mathrm{End}\,F`$)

For a $`\mu_H`$-stable vector bundle $`F`$ of rank $`r`$:
$`\chi(F^\vee \otimes F) = 2r\chi(F) - (c_1(F) \cdot H)^2 / H^2`$. On the abelian surface
$`\chi = \mathrm{ch}_2`$ and $`c_1(F)`$ is numerically a multiple of $`H`$; the libraries have no
$`\mathrm{ch}_2`$ of vector bundles yet.

> **Named statement**, not yet proved.
>
> CA: `OpenChiEndFormula`: `6nFqTJzr633rSMNP1CYL1cpQv79PVT474F5vMmcYHf5R` (open)

<details><summary>Lean: <code>AbelianPetri.ChiEndFormula</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/2083d5ef3044fb5e97c09cacbdf96edcba8f73dd/AbelianPetri/BogomolovProof.lean#L572">BogomolovProof.lean:572</a>)</summary>

```lean
def ChiEndFormula : Prop :=
  ∀ F : X.left.Modules, AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F →
    IsMuStable X L F →
    (chi X (endSheaf X F) : ℚ) =
      2 * (rk X F : ℚ) * (chi X F : ℚ) - (degH X L F : ℚ) ^ 2 / (2 * (chi X L : ℚ))
```

</details>

## The thesis's own argument

<a id="inf"></a>

### Named statement (The infinitesimal criterion)

If $`\hom(E_{C,A}, i_*(A^\vee \otimes K_C)) = 1`$ on every smooth $`C \in |L|`$, the Petri map is
injective on the generic one (Prop. 1.8 [Pareschi], Cor. 1.9, Lemma 1.10).

> **Named statement**, not yet proved.
>
> CA: `OpenInfinitesimalCriterion`: `9Y8R3hLr8onsh9ZyAPBV2yNDgfapZLKEGnpDygvPVZtC` (open)

<details><summary>Lean: <code>AbelianPetri.InfinitesimalCriterion</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/2083d5ef3044fb5e97c09cacbdf96edcba8f73dd/AbelianPetri/GenericPetri.lean#L113">GenericPetri.lean:113</a>)</summary>

```lean
def InfinitesimalCriterion (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ) : Prop :=
  HomIsOneOnEverySmoothCurve X L n → GenericPetriBasePointFree X L n
```

</details>

---
*Generated from [AbelianPetri@2083d5ef](https://github.com/marcellop71/AbelianPetri/tree/2083d5ef3044fb5e97c09cacbdf96edcba8f73dd) by `wiki/build.py`. Do not edit here: edit `wiki/pages/` in the repository.*
