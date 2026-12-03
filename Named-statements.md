# The named statements

These seven propositions are what the theorem still rests on. Everything else is proved:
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

<details><summary>Lean: <code>AbelianPetri.CokernelPairing</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/a711c2ea3bfebba8b96fdc9b82d9dda22731b0b5/AbelianPetri/CokernelPairing.lean#L30">CokernelPairing.lean:30</a>)</summary>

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

<a id="bert"></a>

### Named statement (The base locus)

For $`n \ge 3`$, $`|L|`$ has no base points; for $`n = 2`$, its base points are closed and simple
(some member is smooth at each). Bertini in characteristic 0 is [proved](Results#bert) for such
systems, so the generic $`C \in |L|`$ is smooth of genus $`n + 1`$. Classically: a $`(1, n)`$
polarisation with $`n \ge 3`$ has base points only along an elliptic curve $`E`$ with $`E \cdot L = 1`$,
excluded when $`\mathrm{NS}(X) = \mathbb{Z}L`$; for $`n = 2`$ the 4 base points are permuted freely by
$`K(L) \cong (\mathbb{Z}/2)^2`$ and $`L^2 = 4`$, so the members meet transversally there.

> **Named statement**, not yet proved.
>
> CA: `OpenBaseLocus`: `EVjENqpQc39DAPqxEA2zRQ3EjrjAxfjPiWcABcUYEK4q` (open)

<details><summary>Lean: <code>AbelianPetri.BaseLocus</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/a711c2ea3bfebba8b96fdc9b82d9dda22731b0b5/AbelianPetri/SimpleBasePoints.lean#L646">SimpleBasePoints.lean:646</a>)</summary>

```lean
def BaseLocus (X : Over (Spec (.of ℂ))) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  (3 ≤ n → LinearSystemBasePointFree X L) ∧ (n = 2 → SimpleBasePoints X L)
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

<details><summary>Lean: <code>AbelianPetri.ExistsBNPieces</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/a711c2ea3bfebba8b96fdc9b82d9dda22731b0b5/AbelianPetri/SardStrata.lean#L337">SardStrata.lean:337</a>)</summary>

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

<details><summary>Lean: <code>AbelianPetri.DegreeBound</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/a711c2ea3bfebba8b96fdc9b82d9dda22731b0b5/AbelianPetri/SardStrata.lean#L342">SardStrata.lean:342</a>)</summary>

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

<details><summary>Lean: <code>AbelianPetri.LineBundleH0</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/a711c2ea3bfebba8b96fdc9b82d9dda22731b0b5/AbelianPetri/SardStrata.lean#L267">SardStrata.lean:267</a>)</summary>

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

<details><summary>Lean: <code>AbelianPetri.TrivialH0</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/a711c2ea3bfebba8b96fdc9b82d9dda22731b0b5/AbelianPetri/SardStrata.lean#L276">SardStrata.lean:276</a>)</summary>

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

<details><summary>Lean: <code>AbelianPetri.Pareschi18NormalSpan</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/a711c2ea3bfebba8b96fdc9b82d9dda22731b0b5/AbelianPetri/SardDecomposition.lean#L132">SardDecomposition.lean:132</a>)</summary>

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
*Generated from [AbelianPetri@a711c2ea](https://github.com/marcellop71/AbelianPetri/tree/a711c2ea3bfebba8b96fdc9b82d9dda22731b0b5) by `wiki/build.py`. Do not edit here: edit `wiki/pages/` in the repository.*
