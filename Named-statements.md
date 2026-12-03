# The named statements

These eleven propositions are what the theorem still rests on. Everything else is proved:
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

<details><summary>Lean: <code>AbelianPetri.TwistFamily</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/4bd45fbb912d2e4e8426ed84abd3bcadd6414871/AbelianPetri/CokernelTwist.lean#L229">CokernelTwist.lean:229</a>)</summary>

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

Two members $`C_1`$, $`C_2`$ with no common curve component exist ([proved](Results#bert)); with
$`Z = C_1 \cap C_2`$ and $`\mu(x)`$ the length of $`\mathcal{O}_{Z,x}`$, three facts bound the multiplicities:

<a id="len"></a>

### Named statement (The Koszul identity)

$`\chi(\mathcal{O}_Z) = L \cdot L`$, from $`0 \to L^{-2} \to L^{-1} \oplus L^{-1} \to \mathcal{O}_X \to \mathcal{O}_Z \to 0`$.

> **Named statement**, not yet proved.
>
> CA: `OpenKoszulIdentity`: `G2PP1NfVnuHV4A5RW2vAzTWoSH1GAsL5hwL8FLdqUJpe` (open)

<details><summary>Lean: <code>AbelianPetri.KoszulIdentity</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/4bd45fbb912d2e4e8426ed84abd3bcadd6414871/AbelianPetri/LengthBound.lean#L56">LengthBound.lean:56</a>)</summary>

```lean
def KoszulIdentity (hd : topologicalKrullDim X.left ≤ ((2 : ℕ) : WithBot ℕ∞)) : Prop :=
  ∀ s₁ s₂ : Γ(L, ⊤), s₁ ≠ 0 → s₂ ≠ 0 →
    (∀ x ∈ ((meet L s₁ s₂).support : Set X.left), IsClosed ({x} : Set X.left)) →
    chi X (structSheaf (meet L s₁ s₂)) = intersectionNumber ℂ X.hom (𝟙 X.left) 2 hd ![L, L]
```

</details>

<a id="zdl"></a>

### Named statement (Lengths)

On a subscheme with finitely many points the lengths are at least 1 on the support and sum to at
most $`\chi(\mathcal{O}_Z)`$.

> **Named statement**, not yet proved.
>
> CA: `OpenZeroDimLength`: `GuLeo9ZjsRumPQcibG5yfGBmEKWX4rTZS8ggvMWaN38S` (open)

<details><summary>Lean: <code>AbelianPetri.ZeroDimLength</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/4bd45fbb912d2e4e8426ed84abd3bcadd6414871/AbelianPetri/LengthBound.lean#L49">LengthBound.lean:49</a>)</summary>

```lean
def ZeroDimLength : Prop :=
  ∀ Z : X.left.IdealSheafData, (∀ x ∈ (Z.support : Set X.left), IsClosed ({x} : Set X.left)) →
    (∀ x ∈ (Z.support : Set X.left), 1 ≤ len Z x) ∧
    ∀ s : Finset X.left, (↑s : Set X.left) ⊆ Z.support → ∑ x ∈ s, len Z x ≤ chi X (structSheaf Z)
```

</details>

<a id="llo"></a>

### Named statement (Length one)

At a point where $`\mathcal{O}_{Z,x}`$ has length one, the local equations $`f_1, f_2`$ of the two
members generate the maximal ideal. Then some equation is not in $`\mathfrak{m}_x^2`$ (proved, by
Nakayama): the point is a simple base point.

> **Named statement**, not yet proved.
>
> CA: `OpenLocalLengthOne`: `8rw6mqjPo2MjRBamXg6PwaSH5Xb8CSPPr4NPQ3b5vfR8` (open)

<details><summary>Lean: <code>AbelianPetri.LocalLengthOne</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/4bd45fbb912d2e4e8426ed84abd3bcadd6414871/AbelianPetri/LengthBound.lean#L191">LengthBound.lean:191</a>)</summary>

```lean
def LocalLengthOne : Prop :=
  ∀ [FiniteDimensional ℂ (globalSections ℂ X.hom L)] (w₁ w₂ : (GenericAlg.sectionsFamily X L).V)
    (c : (GenericAlg.sectionsFamily X L).Chart) (x : c.U.toScheme), w₁ ≠ 0 → w₂ ≠ 0 →
    (∀ x ∈ ((meet L w₁ w₂).support : Set X.left), IsClosed ({x} : Set X.left)) →
    c.U.ι x ∈ ((meet L w₁ w₂).support : Set X.left) → len (meet L w₁ w₂) (c.U.ι x) = 1 →
    ∃ s ∉ (c.U.toScheme.toSpecΓ x).asIdeal, ∀ p ∈ (c.U.toScheme.toSpecΓ x).asIdeal,
      s * p ∈ Ideal.span {FamilyDivisors.chartFunction c.triv w₁,
        FamilyDivisors.chartFunction c.triv w₂}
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

<details><summary>Lean: <code>AbelianPetri.ChiProduct</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/4bd45fbb912d2e4e8426ed84abd3bcadd6414871/AbelianPetri/KLRiemannRoch.lean#L44">KLRiemannRoch.lean:44</a>)</summary>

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

<details><summary>Lean: <code>AbelianPetri.ChiKernelLe</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/4bd45fbb912d2e4e8426ed84abd3bcadd6414871/AbelianPetri/KLRiemannRoch.lean#L62">KLRiemannRoch.lean:62</a>)</summary>

```lean
def ChiKernelLe : Prop := chi (X ⊗ X) (mumfordBundle X L) ≤ Nat.card (kernelSet X L)
```

</details>

<a id="sard"></a>

### Named statement (Brill–Noether pieces over $`L`$)

In coordinates on $`H^0(L)`$, for each $`(r, d)`$ there is a scheme $`W`$ of finite type over
$`\mathbb{A}^n`$ (the relative $`W^r_d`$ over the curves of the linear system) whose points cover the
curves on which the Petri map fails with $`h^0(A) = r + 1`$, $`\deg A = d`$, such that at a point of
$`W`$, whenever a tangent direction $`u`$ of $`\mathbb{A}^n`$ lifts to $`W`$, $`A`$ has an invertible
extension $`A_\varepsilon`$ along $`V(t + \varepsilon u)`$ with $`h^0(A_\varepsilon) \ge 2h^0(A)`$.

> **Named statement**, not yet proved.

<details><summary>Lean: <code>AbelianPetri.ExistsPiecesWithTangentBounds</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/4bd45fbb912d2e4e8426ed84abd3bcadd6414871/AbelianPetri/SardBaseChange.lean#L364">SardBaseChange.lean:364</a>)</summary>

```lean
def ExistsPiecesWithTangentBounds : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → ∀ r d : ℕ, 1 ≤ r → d < n →
    Nonempty (PieceWithTangentBounds X L n b r d)
```

</details>

<a id="heps"></a>

### Named statement (Sections over $`\mathbb{C}[\varepsilon]`$)

For a line bundle $`A_\varepsilon`$ on $`C \times \operatorname{Spec}\mathbb{C}[\varepsilon]`$ (or
any first-order deformation) extending $`A`$, $`h^0(A_\varepsilon) \le 2h^0(A)`$. With the previous
statement, $`A`$ extends with all its sections.

> **Named statement**, not yet proved.

<details><summary>Lean: <code>AbelianPetri.H0EpsUpperBound</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/4bd45fbb912d2e4e8426ed84abd3bcadd6414871/AbelianPetri/SardBaseChange.lean#L297">SardBaseChange.lean:297</a>)</summary>

```lean
def H0EpsUpperBound : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (v : EmbeddedFirstOrder X L t)
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (Aε : v.Z.Modules), Stacks.Ample.IsInvertibleModule v.Z Aε →
    Nonempty ((Scheme.Modules.pullback v.j).obj Aε ≅ lineBundle L t D) →
    Module.finrank ℂ (cohomologyOverField ℂ (v.ι ≫ pullback.fst X.hom dualStructure ≫ X.hom)
      Aε 0) ≤ 2 * h0 (curveOf X L t) D
```

</details>

Every section of $`L`$ over $`X \times \operatorname{Spec}\mathbb{C}[\varepsilon]`$ is
$`a + \varepsilon w`$ (flat base change, [proved](Results#l110)). Two facts make every deformation of
$`C_t`$ inside $`|L|`$ of the form $`V(t + \varepsilon u)`$:

<a id="lin"></a>

### Named statement (Closed fibre)

If $`V(a + \varepsilon w)`$ is a first-order deformation of $`C_t`$, then $`V(a) = C_t`$.

> **Named statement**, not yet proved.

<details><summary>Lean: <code>AbelianPetri.ZeroSchemeClosedFibre</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/4bd45fbb912d2e4e8426ed84abd3bcadd6414871/AbelianPetri/SardBaseChange.lean#L237">SardBaseChange.lean:237</a>)</summary>

```lean
def ZeroSchemeClosedFibre : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (t : Γ(L, ⊤)) (v : EmbeddedFirstOrder X L t) (a w : Γ(L, ⊤)),
    (∃ e : v.Z ≅ (Stacks.RegularSectionSequence.zeroScheme (pullback X.hom dualStructure) (epsBundle X L)
        (pullbackGlobal (pullback.fst X.hom dualStructure) L a +
          epsFn X • pullbackGlobal (pullback.fst X.hom dualStructure) L w)).subscheme,
      e.hom ≫ (Stacks.RegularSectionSequence.zeroScheme (pullback X.hom dualStructure) (epsBundle X L)
        (pullbackGlobal (pullback.fst X.hom dualStructure) L a +
          epsFn X • pullbackGlobal (pullback.fst X.hom dualStructure) L w)).subschemeι = v.ι) →
    Stacks.RegularSectionSequence.zeroScheme X.left L a =
      Stacks.RegularSectionSequence.zeroScheme X.left L t
```

</details>

<a id="unit"></a>

### Named statement (Same zero scheme)

On an integral scheme, two sections of an invertible sheaf with the same zero scheme differ by a
unit.

> **Named statement**, not yet proved.

<details><summary>Lean: <code>AbelianPetri.SameZeroSchemeUnit</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/4bd45fbb912d2e4e8426ed84abd3bcadd6414871/AbelianPetri/SardBaseChange.lean#L252">SardBaseChange.lean:252</a>)</summary>

```lean
def SameZeroSchemeUnit : Prop :=
  ∀ (Y : Scheme.{0}) [IsIntegral Y] (M : Y.Modules) [Stacks.Ample.IsInvertibleModule Y M]
    (a t : Γ(M, ⊤)), Stacks.RegularSectionSequence.zeroScheme Y M a =
      Stacks.RegularSectionSequence.zeroScheme Y M t → ∃ r : Γ(Y, ⊤), IsUnit r ∧ a = r • t
```

</details>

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

<details><summary>Lean: <code>AbelianPetri.Pareschi18Split</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/4bd45fbb912d2e4e8426ed84abd3bcadd6414871/AbelianPetri/InfinitesimalProof.lean#L152">InfinitesimalProof.lean:152</a>)</summary>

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
*Generated from [AbelianPetri@4bd45fbb](https://github.com/marcellop71/AbelianPetri/tree/4bd45fbb912d2e4e8426ed84abd3bcadd6414871) by `wiki/build.py`. Do not edit here: edit `wiki/pages/` in the repository.*
