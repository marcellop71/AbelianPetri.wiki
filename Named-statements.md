# The named statements

These four propositions are what the theorem still rests on. Everything else is proved:
among other things [Prop. 2.1](Results#lmstab), [stable extensions](Results#ext),
[Bogomolov's inequality](Results#bog), [Prop. 3.15](Results#p315), whose new proof makes
Mukai's theorem and Prop. 3.14 unnecessary, and [Lemma 1.10](Results#l110). Each is stated in
Lean for given $`(X, L, n)`$; closed over the setting of the theorem it is a single proposition,
published as a CA open point (`OpenPoints.lean`).

## A construction on the curve

The canonical sequence $`0 \to \mathcal{O}_X^h \to E_{C,A} \to i_*(A^\vee \otimes K_C) \to 0`$ of
chapter 3 is [proved](Results#cs).

## Chapter 1

The infinitesimal criterion is proved from the statements below ([how](Results#l110)). The
family argument of Cor. 1.9 runs over $`|L|`$ alone: deformations of $`C`$ that translate it are
abstractly trivial, so $`A`$ extends along them for free.

The base locus of $`|L|`$ is [counted](Results#bert): if nonempty it has at most $`L^2 = 2n`$ points
with multiplicity and at least $`|K(L)| = n^2`$, so it is empty for $`n \ge 3`$ and consists of 4
simple points for $`n = 2`$; Bertini then gives a smooth generic $`C \in |L|`$. Its points are closed ([proved](Results#bert): every member has a single curve component,
since $`L \cdot W > 0`$ is divisible by $`L^2 = 2n`$ for every curve $`W`$). Two facts are used:

Two members $`C_1`$, $`C_2`$ with no common curve component exist ([proved](Results#bert)); with
$`Z = C_1 \cap C_2`$ and $`\mu(x)`$ the length of $`\mathcal{O}_{Z,x}`$, the lengths are at least 1 and sum
to at most $`\chi(\mathcal{O}_Z)`$, and length one makes $`x`$ a simple base point (both
[proved](Results#bert)). By the Koszul identity $`\chi(\mathcal{O}_Z) = L \cdot L = 2n`$, also
[proved](Results#bert), the multiplicities sum to at most $`2n`$.

$`K(L) = \{a : t_a^* L \cong L\}`$ is the kernel of the additive map $`\varphi_L(a) = [t_a^*L] - [L]`$,
and translations by it preserve the base locus and act freely on its points ([proved](Results#bert)).
Its order is at least $`\chi(L)^2 = n^2`$ by Mumford's argument on $`X \times X`$ with
$`M = \mu^* L \otimes \mathrm{pr}_2^* L^\vee`$: the shear $`(x, y) \mapsto (x + y, y)`$ carries
$`\mathrm{pr}_1^* L \otimes \mathrm{pr}_2^* L^\vee`$ to $`M`$ (proved), and Künneth $`\chi(\mathrm{pr}_1^* L \otimes \mathrm{pr}_2^* L^\vee) = \chi(L)\chi(L^\vee)`$ is
[proved](Results#bert) (Leray along the second factor). What is left:

<a id="kl"></a>

### Named statement (Leray along the first factor)

$`\chi(M) \le |K(L)|`$: the higher direct images $`R^i \mathrm{pr}_{1*} M`$ live on $`K(L)`$, only for
$`i = 2`$, with length one at each point.

> **Named statement**, not yet proved.

<details><summary>Lean: <code>AbelianPetri.ChiKernelLe</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/15e33e9c49e85a37210597370646f618999f1861/AbelianPetri/KLRiemannRoch.lean#L62">KLRiemannRoch.lean:62</a>)</summary>

```lean
def ChiKernelLe : Prop := chi (X ⊗ X) (mumfordBundle X L) ≤ Nat.card (kernelSet X L)
```

</details>

Over $`\mathbb{A}^n = H^0(L)`$ the universal curve $`V(\sum x_i b_i) \subset X \times \mathbb{A}^n`$ is
defined; restricted along $`c + \varepsilon u`$ it is $`V(t + \varepsilon u)`$, and a line bundle on a
first-order deformation fits in $`0 \to A \to A_\varepsilon \to A \to 0`$ (both [proved](Results#l110)).
Two statements give the Brill–Noether pieces:

<a id="sard"></a>

### Named statement (Brill–Noether strata over $`L`$)

For each $`(r, d)`$ there is a reduced scheme $`W`$ of finite type over $`\mathbb{A}^n`$ (the relative
$`W^r_d`$) whose points cover the curves on which the Petri map fails with $`h^0(A) = r + 1`$,
$`\deg A = d`$, carrying a line bundle on the universal curve over $`W`$ whose fibres are the $`A`$.

> **Named statement**, not yet proved.

<details><summary>Lean: <code>AbelianPetri.ExistsBNStratumFamily</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/15e33e9c49e85a37210597370646f618999f1861/AbelianPetri/SardFamily.lean#L615">SardFamily.lean:615</a>)</summary>

```lean
def ExistsBNStratumFamily : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → ∀ r d : ℕ, 1 ≤ r → d < n →
    Nonempty (BNStratumFamily X L n b r d)
```

</details>

<a id="heps"></a>

### Named statement (Grauert over $`\mathbb{C}[\varepsilon]`$)

For a proper flat family over a reduced base of finite type with $`h^0 = m`$ on every fibre, the
restriction to any $`\mathbb{C}[\varepsilon]`$-point has $`h^0 \ge 2m`$.

> **Named statement**, not yet proved.

<details><summary>Lean: <code>AbelianPetri.GrauertDualNumbers</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/15e33e9c49e85a37210597370646f618999f1861/AbelianPetri/SardFamily.lean#L559">SardFamily.lean:559</a>)</summary>

```lean
def GrauertDualNumbers : Prop :=
  ∀ (W : Scheme.{0}) [IsReduced W] (s : W ⟶ Spec (.of ℂ)) [LocallyOfFiniteType s]
    (P : Scheme.{0}) (q : P ⟶ W) [IsProper q] [Flat q] (𝒜 : P.Modules)
    [Stacks.Ample.IsInvertibleModule P 𝒜] (m : ℕ),
    (∀ w : Spec (.of ℂ) ⟶ W, w ≫ s = 𝟙 _ →
      Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd q w)
        ((Scheme.Modules.pullback (pullback.fst q w)).obj 𝒜) 0) = m) →
    ∀ ξ' : Spec (.of (DualNumber ℂ)) ⟶ W, ξ' ≫ s = dualStructure →
      2 * m ≤ Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd q ξ' ≫ dualStructure)
        ((Scheme.Modules.pullback (pullback.fst q ξ')).obj 𝒜) 0)
```

</details>

Every section of $`L`$ over $`X \times \operatorname{Spec}\mathbb{C}[\varepsilon]`$ is
$`a + \varepsilon w`$ (flat base change, [proved](Results#l110)). Every deformation of $`C_t`$ inside $`|L|`$ is
of the form $`V(t + \varepsilon u)`$ ([proved](Results#l110): zero schemes commute with restriction to the closed
fibre, and two sections with the same zero scheme differ by a unit).

<a id="par"></a>

### Named statement (Prop. 1.8 [Pareschi])

Two families of first-order deformations of $`C = V(t)`$ in $`X`$ are built: $`V(t + \varepsilon s)`$
for $`s \in H^0(L)`$ (flat over $`\mathbb{C}[\varepsilon]`$ with closed fibre $`C`$), with normal
section $`s|_C`$, and the translation $`c \mapsto c + \varepsilon\xi`$ by a tangent vector $`\xi`$ of
$`X`$ at the origin. The restrictions $`s|_C`$ have codimension at most 2 in $`H^0(N_C)`$
([proved](Results#l110)). The statement: there is a normal map $`n_T`$ of the translations whose
images span 2 dimensions modulo the restrictions, and if $`A`$ extends with all its sections along
the deformation with normal section $`u`$, then $`\nu(u)`$ vanishes on the image of $`\delta(C, A)`$,
where $`\nu \colon H^0(N_C) \cong H^0(K_C) \cong H^1(\mathcal{O}_C)^\vee`$ is Serre duality.

> **Named statement**, not yet proved.
>
> CA: `OpenPareschi18Split`: `9ezQq85SPTgUxXWLAuZWrFtDSP4chu9kHKibJQWQunm9` (open)

<details><summary>Lean: <code>AbelianPetri.Pareschi18Split</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/15e33e9c49e85a37210597370646f618999f1861/AbelianPetri/InfinitesimalProof.lean#L152">InfinitesimalProof.lean:152</a>)</summary>

```lean
def Pareschi18Split (n : ℕ) : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    2 ≤ h0 (curveOf X L t) D → divDeg D < n →
    ∀ s, IsLMData L t D s →
    ∃ (c : Costruzione L t D K s) (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
        cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1)
      (ν : EmbeddedFirstOrder X L t →
        Module.Dual ℂ (cohomologyOverField ℂ (curveOf X L t) (structureModule _) 1)),
      Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d ∧
      (∀ v, ExtendsWithSections v D → ∀ w, ν v (c.delta d w) = 0) ∧
      (∀ η, η ≠ 0 → ∃ v, ν v η ≠ 0)
```

</details>

---
*Generated from [AbelianPetri@15e33e9c](https://github.com/marcellop71/AbelianPetri/tree/15e33e9c49e85a37210597370646f618999f1861) by `wiki/build.py`. Do not edit here: edit `wiki/pages/` in the repository.*
