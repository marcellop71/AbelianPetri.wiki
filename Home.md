# The Petri property for curves on abelian surfaces

A readable version of the Lean formalization of M. Paris, *La proprietà di Petri per curve su
superfici abeliane*, PhD thesis, Sapienza Università di Roma, 2000 (advisor G. Pareschi), in
mathematical notation.

<a id="main"></a>

### Theorem (Paris 2000)

Let $`X`$ be a complex abelian surface with $`\mathrm{NS}(X) = \mathbb{Z}\,c_1(H)`$, of type $`(1,n)`$
with $`n \ge 2`$, so that every smooth $`C \in |H|`$ has genus $`g = n+1`$. Then

1. on every smooth $`C \in |H|`$ there is no $`g^r_d`$ with $`\rho(g,r,d) < -r(r+2)`$ (Cor. 2.2);
2. on the generic $`C \in |H|`$, for $`d \ne g-1`$, the Petri map $`\mu_0`$ is injective for every
   $`A`$ with $`h^0(A) = r+1`$ and $`\deg A = d`$ (Prop. 3.2):

```math
\mu_0 \colon H^0(C, A) \otimes H^0(C, K_C \otimes A^\vee) \longrightarrow H^0(C, K_C).
```

In Lean the polarization is an ample $`L`$ with $`h^0(L) = n`$ and $`\mathrm{Pic}\,X = \mathbb{Z}[L] + \mathrm{Pic}^0 X`$; the curves of $`|L|`$ are the zero schemes $`C_t`$ of the sections $`t \ne 0`$; *generic* means off the zero set of a nonzero polynomial in the coordinates of a basis of $`H^0(X, L)`$.

> **Proved from** the named statements [Euler characteristic of the structure sheaf](Named-statements#chi), [Degrees are divisible](Named-statements#degdiv), [Flat subsheaves of trivial sheaves](Named-statements#flat), [Global generation by a basis](Named-statements#gen), [The image on the curve](Named-statements#image), [The canonical map](Named-statements#can), [Counting homomorphisms](Named-statements#count), [Bogomolov's inequality](Named-statements#bog), [Mukai, homogeneous kernels](Named-statements#mukai), [Prop. 2.1 for $`E`$](Named-statements#lmstable), [Prop. 3.14](Named-statements#p314), [Prop. 3.15, stable extensions](Named-statements#ext), [Prop. 3.15](Named-statements#p315), [The infinitesimal criterion](Named-statements#inf).
>
> CA: `MainTheorem`: `GVr72fsMAoYU33ezD1T7BEtfxoSdQp5mvV2RhUcUdSNB` (definition); `mainTheorem_of_openPoints`: `ENE2dWbSeL7yCBf2rmLpxHNzQ8Uphj7Jvt1mRNV6VWbb` (conditional)

<details><summary>Lean: <code>AbelianPetri.MainTheorem</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/ffbf1ebed16a385c90a858fc7d5dfd774c47f142/AbelianPetri/Statement.lean#L155">Statement.lean:155</a>)</summary>

```lean
def MainTheorem : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
    topologicalKrullDim X.left = 2 →
  ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
    Scheme.Modules.IsAmple X.left L →
  ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
    (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
      c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
        (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
        Faltings.picZero ℂ X) →
    -- 1. every smooth curve of `|L|`
    (∀ t : Γ(L, ⊤), t ≠ 0 → Smooth (curveOf X L t) →
      IsSmoothCurveOfGenus X L t (n + 1) ∧
      ∀ r d : ℕ, 1 ≤ r → rho (n + 1) r d < -(r * (r + 2)) →
        NoLineBundle' (curveOf X L t) r d) ∧
    -- 2. the generic curve of `|L|`
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧
      ∀ r d : ℕ, 1 ≤ r → d ≠ n → PetriCondition' (curveOf X L t) r d)
```

</details>
<details><summary>Lean: <code>AbelianPetri.mainTheorem_of_openPoints</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/ffbf1ebed16a385c90a858fc7d5dfd774c47f142/AbelianPetri/OpenPoints.lean#L70">OpenPoints.lean:70</a>)</summary>

```lean
theorem mainTheorem_of_openPoints (hO : OpenChiStructureZero) (hdiv : OpenDegreeDivisible)
    (hF : OpenFlatInTrivial) (hgen : OpenLMGeneration) (hImg : OpenImageOnCurve)
    (hcan : OpenCanonicalMap) (hcount : OpenHomCount) (hBog : OpenBogomolovSemistable)
    (hM : OpenMukaiKernelHomogeneous) (hE : OpenLMStableE) (h314 : OpenProp314)
    (hext : OpenExtensionStable) (h315 : OpenProp315) (h1 : OpenInfinitesimalCriterion) :
    MainTheorem
```

</details>

## Where the proof stands

The theorem is proved from **14 named statements**: propositions the formalization does not
prove yet. Each is a hypothesis of the theorems that use it, never an axiom, so `#print axioms`
shows only `propext`, `Classical.choice` and `Quot.sound`, and the list of named statements is
exactly what the theorem still rests on.

| kind | statements |
|---|---|
| named statements | 14: [Euler characteristic of the structure sheaf](Named-statements#chi), [Degrees are divisible](Named-statements#degdiv), [Flat subsheaves of trivial sheaves](Named-statements#flat), [Global generation by a basis](Named-statements#gen), [Counting homomorphisms](Named-statements#count), [The image on the curve](Named-statements#image), [The canonical map](Named-statements#can), [Bogomolov's inequality](Named-statements#bog), [Mukai, homogeneous kernels](Named-statements#mukai), [Prop. 2.1 for $`E`$](Named-statements#lmstable), [Prop. 3.14](Named-statements#p314), [Prop. 3.15, stable extensions](Named-statements#ext), [Prop. 3.15](Named-statements#p315), [The infinitesimal criterion](Named-statements#inf) |
| CA status of the theorem | conditional, on 14 open points |

## How to read these pages

Every box states a declaration of the Lean source in ordinary notation. Under the box:

- its **status**, read from the Lean source: *proved*; *proved from* the named statements and
  intermediate statements it takes as hypotheses (each linked); or *named statement*, not yet
  proved;
- its **content address** ([CA](https://github.com/proofinity-it/CA)): an id computed from the
  elaborated statement, independent of names and files (see [Content addresses](Content-addresses));
- the **Lean text** of the declaration, copied from the source at the commit named at the bottom
  of the page, with a link to the line.

The typeset statement is our reading of that Lean text; the Lean text is what is checked.

## Pages

- [The argument, from the theorem down](The-argument)
- [The named statements](Named-statements)
- [Results on the surface and on the curve](Results)
- [Notes on the thesis](Notes-on-the-thesis)
- [Content addresses](Content-addresses)

---
*Generated from [AbelianPetri@ffbf1ebe](https://github.com/marcellop71/AbelianPetri/tree/ffbf1ebed16a385c90a858fc7d5dfd774c47f142) by `wiki/build.py`. Do not edit here: edit `wiki/pages/` in the repository.*
