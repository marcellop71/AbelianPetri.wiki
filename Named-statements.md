# The named statements

These three propositions are what the theorem still rests on. Eleven more are now proved or no
longer needed, among them [divisible degrees](Results#div), [flat subsheaves](Results#flat),
[Prop. 2.1](Results#lmstab), [stable extensions](Results#ext) and
[Prop. 3.15](Results#p315), whose new proof makes Mukai's theorem and Prop. 3.14 unnecessary.
Each is stated in Lean for given $`(X, L, n)`$; closed over the setting of the theorem it is a
single proposition, published as a CA open point (`OpenPoints.lean`).

## A construction

<a id="cs"></a>

### Named statement (The canonical sequence)

For $`K`$ canonical there is an exact sequence
$`0 \to \mathcal{O}_X^m \to E_{C,A} \to i_*(A^\vee \otimes K_C) \to 0`$ with nonzero quotient map: the dual
of $`0 \to E^\vee \to H^0(A) \otimes \mathcal{O}_X \to i_*A \to 0`$, since
$`\mathcal{E}xt^1(i_*A, \mathcal{O}_X) \cong i_*(A^\vee \otimes K_C)`$ (p. 8, §3).

> **Named statement**, not yet proved.
>
> CA: `OpenCanonicalSequence`: `DJkUAx7bExbP8jx5TAUKgKuGA27bDaFganvQVznUW2Sn` (open)

<details><summary>Lean: <code>AbelianPetri.CanonicalSequence</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/6c283259863bea76150343951b66489f46bfeaa1/AbelianPetri/Prop315Proof.lean#L304">Prop315Proof.lean:304</a>)</summary>

```lean
def CanonicalSequence : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s →
    ∃ (m : ℕ) (ι : trivialSheaf X.left m ⟶ lmE _ s) (can : lmE _ s ⟶ pushedLineBundle L t (K - D))
      (w : ι ≫ can = 0), (ShortComplex.mk ι can w).ShortExact ∧ can ≠ 0
```

</details>

## A big theorem

<a id="bog"></a>

### Named statement (Bogomolov's inequality)

$`\lambda(F) \ge 0`$ for every $`\mu_H`$-semistable $`F`$ (p. 14).

> **Named statement**, not yet proved.
>
> CA: `OpenBogomolovSemistable`: `HUqL5fQXrazqWaDEbMgaW1nMCJq7bDEqaVDXSUAuFJv4` (open)

<details><summary>Lean: <code>AbelianPetri.BogomolovSemistable</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/6c283259863bea76150343951b66489f46bfeaa1/AbelianPetri/NoLineBundle.lean#L96">NoLineBundle.lean:96</a>)</summary>

```lean
def BogomolovSemistable : Prop :=
  ∀ F : X.left.Modules, IsMuSemistable X L F → 0 ≤ lam X L F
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

<details><summary>Lean: <code>AbelianPetri.InfinitesimalCriterion</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/6c283259863bea76150343951b66489f46bfeaa1/AbelianPetri/GenericPetri.lean#L113">GenericPetri.lean:113</a>)</summary>

```lean
def InfinitesimalCriterion (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ) : Prop :=
  HomIsOneOnEverySmoothCurve X L n → GenericPetriBasePointFree X L n
```

</details>

---
*Generated from [AbelianPetri@6c283259](https://github.com/marcellop71/AbelianPetri/tree/6c283259863bea76150343951b66489f46bfeaa1) by `wiki/build.py`. Do not edit here: edit `wiki/pages/` in the repository.*
