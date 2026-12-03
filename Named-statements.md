# The named statements

These eight propositions are what the theorem still rests on. Everything else is proved:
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
are maps $`\varphi_k \colon N \to L|_C`$, one for each section $`s_k`$ of $`A`$, not all zero, such that
$`\sum_k v_k \varphi_k = 0`$ for every local section $`v`$ of $`E^\vee`$. Then $`A \cong L|_C \otimes N^{-1}`$
by equal degrees, so $`N \cong A^\vee \otimes K_C`$ and $`0 \to \mathcal{O}_X^h \to E_{C,A} \to i_*(A^\vee \otimes K_C) \to 0`$ is exact (classically, $`\mathcal{E}xt^1(i_*A, \mathcal{O}_X) \cong i_*(A^\vee \otimes K_C)`$, p. 8, §3).

> **Named statement**, not yet proved.
>
> CA: `OpenTwistFamily`: `9gyBrf7XaJt1bmrZTjFtcSkRxLihEgWzTu9DMvkULWZi` (open)

<details><summary>Lean: <code>AbelianPetri.TwistFamily</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/756826adcf0195317f93853bf3ed785d59578a00/AbelianPetri/CokernelTwist.lean#L229">CokernelTwist.lean:229</a>)</summary>

```lean
def TwistFamily (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s →
    ∀ (N : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
      [SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.presheaf
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.2 N],
      Nonempty ((Scheme.Modules.pushforward (curveι L t)).obj N ≅ cokernel (lmIota _ s)) →
    ∃ (φ : Fin (h0 (curveOf X L t) D) → (N ⟶ (Scheme.Modules.pullback (curveι L t)).obj L)),
      (∃ k, φ k ≠ 0) ∧ kernel.ι (evalMapX s) ≫ twistFamilyMap (curveι L t) φ = 0
```

</details>

## Chapter 1

The infinitesimal criterion is proved from the statements below ([how](Results#l110)). The
family argument of Cor. 1.9 runs over $`|L|`$ alone: deformations of $`C`$ that translate it are
abstractly trivial, so $`A`$ extends along them for free.

The base locus of $`|L|`$ is [counted](Results#bert): if nonempty it has at most $`L^2 = 2n`$ points
with multiplicity and at least $`|K(L)| = n^2`$, so it is empty for $`n \ge 3`$ and consists of 4
simple points for $`n = 2`$; Bertini then gives a smooth generic $`C \in |L|`$. Its points are closed ([proved](Results#bert): every member has a single curve component,
since $`L \cdot W > 0`$ is divisible by $`L^2 = 2n`$ for every curve $`W`$). Two facts are used:

<a id="len"></a>

### Named statement (Multiplicities)

At each base point the local intersection multiplicity of two general members is at least 1,
equal to 1 only where the members are smooth, and these multiplicities sum to at most
$`C_1 \cdot C_2 = L^2 = 2n`$.

> **Named statement**, not yet proved.
>
> CA: `OpenBaseLengthBound`: `7ouUauJ27JptNaHbyFCWCvybhtAAZmTHDMuVjQr9sTtE` (open)

<details><summary>Lean: <code>AbelianPetri.BaseLengthBound</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/756826adcf0195317f93853bf3ed785d59578a00/AbelianPetri/BaseLocusCount.lean#L203">BaseLocusCount.lean:203</a>)</summary>

```lean
def BaseLengthBound (n : ℕ) : Prop :=
  ∀ [FiniteDimensional ℂ (Stacks.Bertini.globalSections ℂ X.hom L)],
    BaseLocusCount.LengthBound (GenericAlg.sectionsFamily X L) (2 * n)
```

</details>

$`K(L) = \{a : t_a^* L \cong L\}`$ is the kernel of the additive map $`\varphi_L(a) = [t_a^*L] - [L]`$,
and translations by it preserve the base locus and act freely on its points ([proved](Results#bert)).
Its order is at least $`\chi(L)^2 = n^2`$ by Mumford's argument on $`X \times X`$ with
$`M = \mu^* L \otimes \mathrm{pr}_2^* L^\vee`$: the shear $`(x, y) \mapsto (x + y, y)`$ carries
$`\mathrm{pr}_1^* L \otimes \mathrm{pr}_2^* L^\vee`$ to $`M`$ (proved), and two facts are used:

<a id="kun"></a>

### Named statement (Künneth for χ)

$`\chi(\mathrm{pr}_1^* L \otimes \mathrm{pr}_2^* L^\vee) = \chi(L)\,\chi(L^\vee)`$ on $`X \times X`$.

> **Named statement**, not yet proved.

<details><summary>Lean: <code>AbelianPetri.ChiProduct</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/756826adcf0195317f93853bf3ed785d59578a00/AbelianPetri/KLRiemannRoch.lean#L44">KLRiemannRoch.lean:44</a>)</summary>

```lean
def ChiProduct : Prop :=
  chi (X ⊗ X) (productBundle X L) = chi X L * chi X (Stacks.Duality.dualModule L)
```

</details>

<a id="kl"></a>

### Named statement (Leray along the first factor)

$`\chi(M) \le |K(L)|`$: the higher direct images $`R^i \mathrm{pr}_{1*} M`$ live on $`K(L)`$, only for
$`i = 2`$, with length one at each point.

> **Named statement**, not yet proved.

<details><summary>Lean: <code>AbelianPetri.ChiKernelLe</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/756826adcf0195317f93853bf3ed785d59578a00/AbelianPetri/KLRiemannRoch.lean#L62">KLRiemannRoch.lean:62</a>)</summary>

```lean
def ChiKernelLe : Prop := chi (X ⊗ X) (mumfordBundle X L) ≤ Nat.card (kernelSet X L)
```

</details>

<a id="sard"></a>

### Named statement (Brill–Noether pieces over $`L`$)

In coordinates on $`H^0(L)`$, for each $`(r, d)`$ there is a scheme $`W`$ of finite type over
$`\mathbb{A}^n`$ (the relative $`W^r_d`$ over the curves of the linear system) whose points cover the
curves on which the Petri map fails with $`h^0(A) = r + 1`$, $`\deg A = d`$, such that at a point of
$`W`$, whenever a tangent direction $`u`$ of $`\mathbb{A}^n`$ lifts to $`W`$, the line bundle $`A`$ extends
with all its sections along $`V(t + \varepsilon u)`$.

> **Named statement**, not yet proved.
>
> CA: `OpenExistsPiecesWithTangents`: `7fuDYV2oQJyZA885Aru7XBRx5qUnrVSzx4kbvDeMq2Zg` (open)

<details><summary>Lean: <code>AbelianPetri.ExistsPiecesWithTangents</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/756826adcf0195317f93853bf3ed785d59578a00/AbelianPetri/SardBN.lean#L126">SardBN.lean:126</a>)</summary>

```lean
def ExistsPiecesWithTangents : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → ∀ r d : ℕ, 1 ≤ r → d < n →
    Nonempty (PieceWithTangents X L n b r d)
```

</details>

<a id="lin"></a>

### Named statement (Deformations inside $`L`$)

Every first-order deformation of $`C_t \subset X`$ cut out by a section of $`L`$ over
$`X \times \operatorname{Spec} \mathbb{C}[\varepsilon]`$ is $`V(t + \varepsilon u)`$ for some
$`u \in H^0(L)`$.

> **Named statement**, not yet proved.
>
> CA: `OpenLinearIsDirection`: `GUJKP8eBMpeF5uW7EdpjH23ZDonmQMGs1nan1XLwd5fa` (open)

<details><summary>Lean: <code>AbelianPetri.LinearIsDirection</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/756826adcf0195317f93853bf3ed785d59578a00/AbelianPetri/SardBN.lean#L89">SardBN.lean:89</a>)</summary>

```lean
def LinearIsDirection : Prop :=
  IsIntegral X.left → IsProper X.hom →
  ∀ (b : Fin n → Γ(L, ⊤)), IsCoordBasis X L b → ∀ (c : Fin n → ℂ),
    IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) →
    ∀ v : EmbeddedFirstOrder X L (comb X L b c), IsLinearDeformation v →
      ∃ u, LinearDirection b c u v
```

</details>

<a id="triv"></a>

### Named statement (Flat base change for $`H^0`$)

On $`C \times \operatorname{Spec} \mathbb{C}[\varepsilon]`$, $`C`$ proper, $`h^0`$ of a line bundle pulled
back from $`C`$ is $`2\,h^0`$; so along a trivial deformation every line bundle extends with all
its sections.

> **Named statement**, not yet proved.

<details><summary>Lean: <code>AbelianPetri.TrivialH0</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/756826adcf0195317f93853bf3ed785d59578a00/AbelianPetri/SardStrata.lean#L276">SardStrata.lean:276</a>)</summary>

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

Two families of first-order deformations of $`C = V(t)`$ in $`X`$ are built: $`V(t + \varepsilon s)`$
for $`s \in H^0(L)`$ (flat over $`\mathbb{C}[\varepsilon]`$ with closed fibre $`C`$, [proved](Results#l110)),
with normal section $`s|_C`$, and the translation $`c \mapsto c + \varepsilon\xi`$ by a tangent
vector $`\xi`$ of $`X`$ at the origin, with normal section $`n_T(\xi)`$. The statement: the $`s|_C`$ and
$`n_T(\xi)`$ span $`H^0(N_C)`$, and if $`A`$ extends with all its sections along the deformation with
normal section $`u`$, then $`\nu(u)`$ vanishes on the image of $`\delta(C, A)`$, where
$`\nu \colon H^0(N_C) \cong H^0(K_C) \cong H^1(\mathcal{O}_C)^\vee`$ is Serre duality. Since $`\nu`$ is
an isomorphism, a $`w`$ with $`\delta(C, A)\,w \ne 0`$ gives a deformation along which $`A`$ does not
extend.

> **Named statement**, not yet proved.
>
> CA: `OpenPareschi18Explicit`: `HxVjwbkVrSGCHsY6Rx8L2U4wTo5UiYPJkxxWeqtAMnP` (open)

<details><summary>Lean: <code>AbelianPetri.Pareschi18Explicit</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/756826adcf0195317f93853bf3ed785d59578a00/AbelianPetri/PareschiExplicit.lean#L632">PareschiExplicit.lean:632</a>)</summary>

```lean
def Pareschi18Explicit (n : ℕ) : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    2 ≤ h0 (curveOf X L t) D → divDeg D < n →
    ∀ s, IsLMData L t D s →
    ∃ (ht : t ≠ 0) (c : Costruzione L t D K s) (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
        cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1)
      (α : normalBundle L t ≅ omegaC L t) (nT : TangentVector X → H0N L t),
      Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d ∧
      NormalSpanning X L t nT ∧
      (∀ s', ExtendsWithSections (linearDeform ht s') D →
        ∀ w, nu L t α (normalOfLinear L t s') (c.delta d w) = 0) ∧
      (∀ ξ, ExtendsWithSections (translationDeform L t ξ) D →
        ∀ w, nu L t α (nT ξ) (c.delta d w) = 0)
```

</details>

---
*Generated from [AbelianPetri@756826ad](https://github.com/marcellop71/AbelianPetri/tree/756826adcf0195317f93853bf3ed785d59578a00) by `wiki/build.py`. Do not edit here: edit `wiki/pages/` in the repository.*
