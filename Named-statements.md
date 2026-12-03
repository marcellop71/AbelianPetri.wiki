# The named statements

These nine propositions are what the theorem still rests on. Everything else is proved:
among other things [Prop. 2.1](Results#lmstab), [stable extensions](Results#ext),
[Bogomolov's inequality](Results#bog), [Prop. 3.15](Results#p315), whose new proof makes
Mukai's theorem and Prop. 3.14 unnecessary, and [Lemma 1.10](Results#l110). Each is stated in
Lean for given $`(X, L, n)`$; closed over the setting of the theorem it is a single proposition,
published as a CA open point (`OpenPoints.lean`).

## A construction on the curve

<a id="cs"></a>

### Named statement (The canonical sequence)

For $`K`$ canonical, the map $`\iota \colon H^0(A)^\vee \otimes \mathcal{O}_X \to E_{C,A}`$ dual to
$`E^\vee \subset H^0(A) \otimes \mathcal{O}_X`$ is injective, its cokernel is $`i_*N`$ for a line
bundle $`N`$ on $`C`$ of degree $`\deg K_C - \deg A`$ (all [proved](Results#cs)). The statement: there
is a nonzero map $`N \otimes A \to L|_C`$. Equal degrees then make it an isomorphism, so
$`N \cong A^\vee \otimes K_C`$ and $`0 \to \mathcal{O}_X^h \to E_{C,A} \to i_*(A^\vee \otimes K_C) \to 0`$ is exact (classically, $`\mathcal{E}xt^1(i_*A, \mathcal{O}_X) \cong i_*(A^\vee \otimes K_C)`$,
p. 8, §3).

> **Named statement**, not yet proved.
>
> CA: `OpenCokernelPairing`: `BzMTs2vLJJBYAXALhFEyqyWJ1e5xY8adRwnvPVsy9EML` (open)

<details><summary>Lean: <code>AbelianPetri.CokernelPairing</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/df9696ceb8dbdac3b91e682e2a3b0591aece0cfa/AbelianPetri/CokernelPairing.lean#L30">CokernelPairing.lean:30</a>)</summary>

```lean
def CokernelPairing (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s →
    ∀ (N : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules),
      Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property N →
      Nonempty ((Scheme.Modules.pushforward (curveι L t)).obj N ≅ cokernel (lmIota _ s)) →
    ∃ γ : curveTensor N (Stacks.Picard.picardRepresentative _
        (divisorClass (curveOf X L t) D)).obj ⟶ (Scheme.Modules.pullback (curveι L t)).obj L,
      γ ≠ 0
```

</details>

## Chapter 1

The infinitesimal criterion is proved from the statements below ([how](Results#l110)). The
family argument of Cor. 1.9 runs over $`|L|`$ alone: deformations of $`C`$ that translate it are
abstractly trivial, so $`A`$ extends along them for free.

The base locus of $`|L|`$ is [counted](Results#bert): if nonempty it has at most $`L^2 = 2n`$ points
with multiplicity and at least $`|K(L)| = n^2`$, so it is empty for $`n \ge 3`$ and consists of 4
simple points for $`n = 2`$; Bertini then gives a smooth generic $`C \in |L|`$. Three facts are used:

<a id="bert"></a>

### Named statement (Closed base points)

The base points of $`|L|`$ are closed points: $`|L|`$ has no fixed component, since a fixed curve
would have class $`mL`$ with $`m \ge 1`$ (as $`\mathrm{NS}(X) = \mathbb{Z}L`$), leaving a moving part of
class $`(1 - m)L`$.

> **Named statement**, not yet proved.
>
> CA: `OpenBasePointsClosed`: `sqi6N5j4zEoAUDrvSuZzHdmX1b8m6MKriDVzChrQNPq` (open)

<details><summary>Lean: <code>AbelianPetri.BasePointsClosed</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/df9696ceb8dbdac3b91e682e2a3b0591aece0cfa/AbelianPetri/BaseLocusCount.lean#L197">BaseLocusCount.lean:197</a>)</summary>

```lean
def BasePointsClosed : Prop :=
  ∀ [FiniteDimensional ℂ (Stacks.Bertini.globalSections ℂ X.hom L)],
    BaseLocusCount.ClosedBasePoints (GenericAlg.sectionsFamily X L)
```

</details>

<a id="len"></a>

### Named statement (Multiplicities)

At each base point the local intersection multiplicity of two general members is at least 1,
equal to 1 only where the members are smooth, and these multiplicities sum to at most
$`C_1 \cdot C_2 = L^2 = 2n`$.

> **Named statement**, not yet proved.
>
> CA: `OpenBaseLengthBound`: `7ouUauJ27JptNaHbyFCWCvybhtAAZmTHDMuVjQr9sTtE` (open)

<details><summary>Lean: <code>AbelianPetri.BaseLengthBound</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/df9696ceb8dbdac3b91e682e2a3b0591aece0cfa/AbelianPetri/BaseLocusCount.lean#L203">BaseLocusCount.lean:203</a>)</summary>

```lean
def BaseLengthBound (n : ℕ) : Prop :=
  ∀ [FiniteDimensional ℂ (Stacks.Bertini.globalSections ℂ X.hom L)],
    BaseLocusCount.LengthBound (GenericAlg.sectionsFamily X L) (2 * n)
```

</details>

<a id="kl"></a>

### Named statement (Translations)

$`K(L) = \{y : t_y^* L \cong L\}`$, a group of order $`\chi(L)^2 = n^2`$, acts freely on the base locus
by translations.

> **Named statement**, not yet proved.
>
> CA: `OpenKLTranslations`: `H7aqK3FE1EqgvPg7XMv8H4XZqHmx1Xob13dJ5dWLkrt1` (open)

<details><summary>Lean: <code>AbelianPetri.KLTranslations</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/df9696ceb8dbdac3b91e682e2a3b0591aece0cfa/AbelianPetri/BaseLocusCount.lean#L208">BaseLocusCount.lean:208</a>)</summary>

```lean
def KLTranslations (n : ℕ) : Prop :=
  ∀ [FiniteDimensional ℂ (Stacks.Bertini.globalSections ℂ X.hom L)],
    BaseLocusCount.FreeSymmetry (GenericAlg.sectionsFamily X L) (n ^ 2)
```

</details>

<a id="sard"></a>

### Named statement (Brill–Noether pieces over $`L`$)

In coordinates on $`H^0(L)`$, for each $`(r, d)`$ there is a scheme $`W`$ of finite type over
$`\mathbb{A}^n`$ (the relative $`W^r_d`$ over the curves of the linear system) whose points cover the
curves on which the Petri map fails with $`h^0(A) = r + 1`$, $`\deg A = d`$, such that at a point of
$`W`$ where every tangent direction of $`\mathbb{A}^n`$ lifts, the curve fails with a line bundle $`A`$
that extends with all its sections along every deformation $`V(t + \varepsilon u)`$.

> **Named statement**, not yet proved.
>
> CA: `OpenExistsBNPieces`: `FNvhMZhGPJz2w4mFHdEzJw2RCqVnk3b68GxKLm6sn67A` (open)

<details><summary>Lean: <code>AbelianPetri.ExistsBNPieces</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/df9696ceb8dbdac3b91e682e2a3b0591aece0cfa/AbelianPetri/SardStrata.lean#L337">SardStrata.lean:337</a>)</summary>

```lean
def ExistsBNPieces : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → ∀ r d : ℕ, 1 ≤ r → d < n →
    Nonempty (BNPiece X L n b r d)
```

</details>

<a id="deg"></a>

### Named statement (A degree bound)

On a smooth projective curve, $`h^0(D) \ge 1`$ implies $`h^0(D) \le \deg D + 1`$.

> **Named statement**, not yet proved.

<details><summary>Lean: <code>AbelianPetri.DegreeBound</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/df9696ceb8dbdac3b91e682e2a3b0591aece0cfa/AbelianPetri/SardStrata.lean#L342">SardStrata.lean:342</a>)</summary>

```lean
def DegreeBound : Prop :=
  ∀ {C : Scheme.{0}} (f : C ⟶ Spec (.of ℂ)) [IsProper f] [Smooth f] [IsCurve ℂ f]
    [IsLocallyNoetherian C] (D : ClosedPoint C →₀ ℤ), 1 ≤ h0 f D → (h0 f D : ℤ) ≤ divDeg D + 1
```

</details>

<a id="lb"></a>

### Named statement (Sections of $`\mathcal{O}(D)`$)

On $`C \in |L|`$ smooth, $`h^0`$ of the line bundle of a divisor $`D`$ is $`\dim L(D)`$.

> **Named statement**, not yet proved.
>
> CA: `OpenLineBundleH0`: `23G79ggzU6KsS2cLT6qyJwn1VFA17LNgrVUFbkxKVi3i` (open)

<details><summary>Lean: <code>AbelianPetri.LineBundleH0</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/df9696ceb8dbdac3b91e682e2a3b0591aece0cfa/AbelianPetri/SardStrata.lean#L267">SardStrata.lean:267</a>)</summary>

```lean
def LineBundleH0 : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (lineBundle L t D) 0) =
      h0 (curveOf X L t) D
```

</details>

<a id="triv"></a>

### Named statement (Flat base change for $`H^0`$)

On $`C \times \operatorname{Spec} \mathbb{C}[\varepsilon]`$, $`C`$ proper, $`h^0`$ of a line bundle pulled
back from $`C`$ is $`2\,h^0`$; so along a trivial deformation every line bundle extends with all
its sections.

> **Named statement**, not yet proved.

<details><summary>Lean: <code>AbelianPetri.TrivialH0</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/df9696ceb8dbdac3b91e682e2a3b0591aece0cfa/AbelianPetri/SardStrata.lean#L276">SardStrata.lean:276</a>)</summary>

```lean
def TrivialH0 : Prop :=
  ∀ {C : Scheme.{0}} (fC : C ⟶ Spec (.of ℂ)) [IsProper fC] (F : C.Modules)
    [Stacks.Ample.IsInvertibleModule C F] {Z : Scheme.{0}} (e : Z ≅ pullback fC dualStructure)
    (f : Z ⟶ Spec (.of ℂ)), f = e.hom ≫ pullback.snd fC dualStructure ≫ dualStructure →
    Module.finrank ℂ (cohomologyOverField ℂ f
      ((Scheme.Modules.pullback (e.hom ≫ pullback.fst fC dualStructure)).obj F) 0) =
      2 * Module.finrank ℂ (cohomologyOverField ℂ fC F 0)
```

</details>

<a id="par"></a>

### Named statement (Prop. 1.8 [Pareschi])

A normal section $`u \in H^0(C, N_C)`$, $`N_C = L|_C \cong K_C`$, gives a first-order deformation
$`V(t + \varepsilon\tilde u)`$ of $`C`$ in $`X`$. If $`A`$ extends along it with all its sections, then
$`\nu(u)`$ vanishes on the image of $`\delta(C, A)`$, where
$`\nu \colon H^0(N_C) \cong H^0(K_C) \cong H^1(\mathcal{O}_C)^\vee`$ is Serre duality. Since $`\nu`$ is
an isomorphism ([proved](Results#l110)), a $`w`$ with $`\delta(C, A)\,w \ne 0`$ gives a deformation
along which $`A`$ does not extend. The deformations used are $`V(t + \varepsilon s)`$, $`s \in H^0(L)`$,
and abstractly trivial ones (vector fields of $`X`$); together they span $`H^0(N_C)`$.

> **Named statement**, not yet proved.
>
> CA: `OpenPareschi18NormalSpan`: `Aws1KPSorAXzPN8fTFwEvaQDxfj3dyzw8mUNd72w2cof` (open)

<details><summary>Lean: <code>AbelianPetri.Pareschi18NormalSpan</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/df9696ceb8dbdac3b91e682e2a3b0591aece0cfa/AbelianPetri/SardDecomposition.lean#L132">SardDecomposition.lean:132</a>)</summary>

```lean
def Pareschi18NormalSpan (n : ℕ) : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    2 ≤ h0 (curveOf X L t) D → divDeg D < n →
    ∀ s, IsLMData L t D s →
    ∃ (c : Costruzione L t D K s) (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
        cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1)
      (α : normalBundle L t ≅ omegaC L t)
      (deform : cohomologyOverField ℂ (curveOf X L t) (normalBundle L t) 0 →
        EmbeddedFirstOrder X L t),
      Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d ∧
      (∀ u, linOrTriv X L t (deform u) → ExtendsWithSections (deform u) D →
        ∀ w, nu L t α u (c.delta d w) = 0) ∧
      DeformSpans X L t deform
```

</details>

---
*Generated from [AbelianPetri@df9696ce](https://github.com/marcellop71/AbelianPetri/tree/df9696ceb8dbdac3b91e682e2a3b0591aece0cfa) by `wiki/build.py`. Do not edit here: edit `wiki/pages/` in the repository.*
