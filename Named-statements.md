# The named statements

These six propositions are what the theorem still rests on. Everything else is proved:
among other things [Prop. 2.1](Results#lmstab), [stable extensions](Results#ext),
[Bogomolov's inequality](Results#bog), [Prop. 3.15](Results#p315), whose new proof makes
Mukai's theorem and Prop. 3.14 unnecessary, and [Lemma 1.10](Results#l110). Each is stated in
Lean for given $`(X, L, n)`$; closed over the setting of the theorem it is a single proposition,
published as a CA open point (`OpenPoints.lean`).

## A construction on the curve

<a id="cs"></a>

### Named statement (The canonical sequence)

For $`K`$ canonical, the map $`\iota \colon H^0(A)^\vee \otimes \mathcal{O}_X \to E_{C,A}`$ dual to
$`E^\vee \subset H^0(A) \otimes \mathcal{O}_X`$ is injective and its cokernel is $`i_*N`$ for a sheaf
$`N`$ on $`C`$, a line bundle (all [proved](Results#cs)). The statement: $`N \otimes A \cong L|_C`$; classically $`\mathcal{E}xt^1(i_*A, \mathcal{O}_X) \cong i_*(A^\vee \otimes K_C)`$ (p. 8, §3). Then
$`0 \to \mathcal{O}_X^h \to E_{C,A} \to i_*(A^\vee \otimes K_C) \to 0`$ is exact.

> **Named statement**, not yet proved.
>
> CA: `OpenCokernelClassInv`: `2Grzq1UqceQYscPKJupDt5F9EipUtGPgVAw2B3RFpfeV` (open)

<details><summary>Lean: <code>AbelianPetri.CokernelClassInv</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/3e6b8e1571a0cce0b6d88b4ef08f50b3a7d4b116/AbelianPetri/CokernelInvertible.lean#L345">CokernelInvertible.lean:345</a>)</summary>

```lean
def CokernelClassInv (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s →
    ∀ (N : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
      (hN : Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property N),
      Nonempty ((Scheme.Modules.pushforward (curveι L t)).obj N ≅ cokernel (lmIota _ s)) →
    ∃ (hM : Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
        ((Scheme.Modules.pullback (curveι L t)).obj L)),
      (Stacks.SheafOfModules.picardClass _ _ N hN :
          Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) +
          divisorClass (curveOf X L t) D =
        (Stacks.SheafOfModules.picardClass _ _ _ hM :
          Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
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

<details><summary>Lean: <code>AbelianPetri.BaseLocus</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/3e6b8e1571a0cce0b6d88b4ef08f50b3a7d4b116/AbelianPetri/SimpleBasePoints.lean#L646">SimpleBasePoints.lean:646</a>)</summary>

```lean
def BaseLocus (X : Over (Spec (.of ℂ))) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  (3 ≤ n → LinearSystemBasePointFree X L) ∧ (n = 2 → SimpleBasePoints X L)
```

</details>

<a id="sard"></a>

### Named statement (A Brill–Noether family over $`L`$)

In coordinates on $`H^0(L)`$ there is a scheme $`W`$ of finite type over $`\mathbb{A}^n`$ (the relative
$`W^r_d`$ over the curves of the linear system) whose points cover the curves on which the Petri
map fails, such that at a point of $`W`$ where every tangent direction of $`\mathbb{A}^n`$ lifts, the
curve fails with a line bundle $`A`$ that extends with all its sections along every deformation
$`V(t + \varepsilon u)`$.

> **Named statement**, not yet proved.
>
> CA: `OpenExistsBNFamily`: `51UG54oPrdAHfCfGoGWoMgBMEimrAMCcC9CCgv3rXDY8` (open)

<details><summary>Lean: <code>AbelianPetri.ExistsBNFamily</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/3e6b8e1571a0cce0b6d88b4ef08f50b3a7d4b116/AbelianPetri/SardDecomposition.lean#L450">SardDecomposition.lean:450</a>)</summary>

```lean
def ExistsBNFamily : Prop := ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → Nonempty (BNFamily X L n b)
```

</details>

<a id="smooth"></a>

### Named statement (Generic smoothness at a point)

A scheme of finite type over $`\mathbb{C}`$ mapping to $`\mathbb{A}^m`$, whose complex points have
Zariski-dense image, has a complex point of a piece smooth over $`\mathbb{A}^m`$.

> **Named statement**, not yet proved.

<details><summary>Lean: <code>AbelianPetri.ExistsSmoothPiece</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/3e6b8e1571a0cce0b6d88b4ef08f50b3a7d4b116/AbelianPetri/SardDecomposition.lean#L297">SardDecomposition.lean:297</a>)</summary>

```lean
def ExistsSmoothPiece : Prop :=
  ∀ (m : ℕ) (W : Scheme.{0}) (s : W ⟶ Spec (.of ℂ)) [LocallyOfFiniteType s] [QuasiCompact s]
    (p : W ⟶ affSp m), p ≫ affStr m = s → PointsDense s p →
    ∃ (V : Scheme.{0}) (ι : V ⟶ W) (c : Fin m → ℂ) (v : Spec (.of ℂ) ⟶ V)
      (_ : LocallyOfFinitePresentation (ι ≫ p)),
      v ≫ ι ≫ s = 𝟙 _ ∧ v ≫ ι ≫ p = evalPt c ∧ ∀ x, v x ∈ (ι ≫ p).smoothLocus
```

</details>

<a id="triv"></a>

### Named statement (Trivial deformations)

On $`C \times \operatorname{Spec} \mathbb{C}[\varepsilon]`$ every line bundle extends with all its
sections.

> **Named statement**, not yet proved.
>
> CA: `OpenTrivialExtends`: `3aQ3aGJTAwZJRkQc4yARSuhNmrzY1VXX138aQQhqAAoz` (open)

<details><summary>Lean: <code>AbelianPetri.TrivialExtends</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/3e6b8e1571a0cce0b6d88b4ef08f50b3a7d4b116/AbelianPetri/SardDecomposition.lean#L97">SardDecomposition.lean:97</a>)</summary>

```lean
def TrivialExtends : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (v : EmbeddedFirstOrder X L t), IsTrivialDeformation v →
    ∀ D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ,
      ExtendsWithSections v D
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

<details><summary>Lean: <code>AbelianPetri.Pareschi18NormalSpan</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/3e6b8e1571a0cce0b6d88b4ef08f50b3a7d4b116/AbelianPetri/SardDecomposition.lean#L132">SardDecomposition.lean:132</a>)</summary>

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
*Generated from [AbelianPetri@3e6b8e15](https://github.com/marcellop71/AbelianPetri/tree/3e6b8e1571a0cce0b6d88b4ef08f50b3a7d4b116) by `wiki/build.py`. Do not edit here: edit `wiki/pages/` in the repository.*
