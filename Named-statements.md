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

For $`K`$ canonical, the map $`\iota \colon H^0(A)^\vee \otimes \mathcal{O}_X \to E_{C,A}`$ is
injective with cokernel $`i_*N`$, $`N`$ a line bundle on $`C`$ of degree $`\deg K_C - \deg A`$, and maps
$`\varphi_k \colon N \to L|_C`$, one for each section of $`A`$, not all zero, satisfy the relation of
$`E^\vee`$ on every stalk (all [proved](Results#cs)). The statement is general: for a closed
immersion $`i`$, $`N`$ invertible and maps $`\varphi_k \colon N \to M`$, a relation
$`\sum_k v_k \varphi_k = 0`$ that holds on stalks holds for the map
$`\mathcal{O}^h \to i_*(M \otimes N^{-1})`$. Then $`A \cong L|_C \otimes N^{-1}`$, so $`N \cong A^\vee \otimes K_C`$ and $`0 \to \mathcal{O}_X^h \to E_{C,A} \to i_*(A^\vee \otimes K_C) \to 0`$ is exact.

> **Named statement**, not yet proved.

<details><summary>Lean: <code>AbelianPetri.StalkTwistRelation</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c89d6c023ee13b880f92e588f5c794305f5dd19c/AbelianPetri/TwistFamilyProof.lean#L315">TwistFamilyProof.lean:315</a>)</summary>

```lean
def StalkTwistRelation : Prop :=
  ∀ {Y C : Scheme.{0}} (i : C ⟶ Y) [IsClosedImmersion i] (N M : C.Modules)
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N] {h : ℕ} (φ : Fin h → (N ⟶ M))
    (F E : Y.Modules) (g : F ⟶ trivialSheaf Y h) (π : E ⟶ (Scheme.Modules.pushforward i).obj N),
    Epi π →
    (∀ (y : Y) (v : modStalk F y) (ψ : modStalk E y),
      ∑ k, coordK y k (stalkHom g y v) •
        stalkHom (π ≫ (Scheme.Modules.pushforward i).map (φ k)) y ψ = 0) →
    g ≫ twistFamilyMap i φ = 0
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
$`Z = C_1 \cap C_2`$ and $`\mu(x)`$ the length of $`\mathcal{O}_{Z,x}`$, the lengths are at least 1 and sum
to at most $`\chi(\mathcal{O}_Z)`$, and length one makes $`x`$ a simple base point (both
[proved](Results#bert)). Also $`L \cdot L = L \cdot C_1`$ (proved). What is left:

<a id="len"></a>

### Named statement (The cut on a curve)

On $`C_1`$: $`L \cdot C_1 = \chi(\mathcal{O}_{C_1 \cap C_2})`$, i.e. $`s_2|_{C_1}`$ cuts out $`C_1 \cap C_2`$ as an
effective Cartier divisor on $`C_1`$.

> **Named statement**, not yet proved.
>
> CA: `OpenCurveCut`: `AahA5nruk6DUd5sU1sBEVT4AJwjV65rap8cEuVjtCj4k` (open)

<details><summary>Lean: <code>AbelianPetri.CurveCut</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c89d6c023ee13b880f92e588f5c794305f5dd19c/AbelianPetri/Koszul.lean#L67">Koszul.lean:67</a>)</summary>

```lean
def CurveCut (hd : topologicalKrullDim X.left ≤ ((2 : ℕ) : WithBot ℕ∞)) : Prop :=
  ∀ (s₁ s₂ : Γ(L, ⊤)) (hs₁ : s₁ ≠ 0), s₂ ≠ 0 →
    (∀ x ∈ ((meet L s₁ s₂).support : Set X.left), IsClosed ({x} : Set X.left)) →
    haveI := isEffectiveCartierDivisor_zeroScheme L s₁ hs₁
    intersectionNumber ℂ X.hom ((zeroScheme X.left L s₁).subschemeι ≫ 𝟙 X.left) 1
        (topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper ℂ X.hom
          (𝟙 X.left) 1 hd (zeroScheme X.left L s₁)) (fun t : Fin 1 => ![L, L] t.succ) =
      chi X (structSheaf (meet L s₁ s₂))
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

<details><summary>Lean: <code>AbelianPetri.ChiProduct</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c89d6c023ee13b880f92e588f5c794305f5dd19c/AbelianPetri/KLRiemannRoch.lean#L44">KLRiemannRoch.lean:44</a>)</summary>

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

<details><summary>Lean: <code>AbelianPetri.ChiKernelLe</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c89d6c023ee13b880f92e588f5c794305f5dd19c/AbelianPetri/KLRiemannRoch.lean#L62">KLRiemannRoch.lean:62</a>)</summary>

```lean
def ChiKernelLe : Prop := chi (X ⊗ X) (mumfordBundle X L) ≤ Nat.card (kernelSet X L)
```

</details>

Over $`\mathbb{A}^n = H^0(L)`$ the universal curve $`V(\sum x_i b_i) \subset X \times \mathbb{A}^n`$ is
defined; two statements give the Brill–Noether pieces:

<a id="sard"></a>

### Named statement (Brill–Noether strata over the universal curve)

For each $`(r, d)`$ there is a scheme $`W`$ of finite type over $`\mathbb{A}^n`$ (the relative $`W^r_d`$)
whose points cover the curves on which the Petri map fails with $`h^0(A) = r + 1`$, $`\deg A = d`$,
such that whenever a tangent direction $`u`$ lifts to $`W`$, $`A`$ has an invertible extension over the
universal curve restricted to $`u`$ with $`h^0 \ge 2h^0(A)`$ (Grauert on the reduced stratum).

> **Named statement**, not yet proved.

<details><summary>Lean: <code>AbelianPetri.ExistsPiecesUniversal</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c89d6c023ee13b880f92e588f5c794305f5dd19c/AbelianPetri/SardUniversal.lean#L544">SardUniversal.lean:544</a>)</summary>

```lean
def ExistsPiecesUniversal : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → ∀ r d : ℕ, 1 ≤ r → d < n →
    Nonempty (PieceUniversal X L n b r d)
```

</details>

<a id="ucb"></a>

### Named statement (The universal curve along a tangent vector)

The universal curve restricted along the $`\mathbb{C}[\varepsilon]`$-point $`c + \varepsilon u`$ of
$`\mathbb{A}^n`$ is $`V(t + \varepsilon u) \subset X \times \operatorname{Spec}\mathbb{C}[\varepsilon]`$.

> **Named statement**, not yet proved.
>
> CA: `OpenUniversalCurveBaseChange`: `egD4eTKBvYHvrLut3yUW2kgYYJfCtxkAxtZMQC3BF8d` (open)

<details><summary>Lean: <code>AbelianPetri.UniversalCurveBaseChange</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c89d6c023ee13b880f92e588f5c794305f5dd19c/AbelianPetri/SardUniversal.lean#L506">SardUniversal.lean:506</a>)</summary>

```lean
def UniversalCurveBaseChange [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (b : Fin n → Γ(L, ⊤)) (c u : Fin n → ℂ),
    ∃ e : pullback (univQ b) (dualPt c u) ≅ (linZ b c u).subscheme,
      e.hom ≫ (linZ b c u).subschemeι = univToXeps b (dualPt c u) (dualPt_affStr c u)
```

</details>

<a id="heps"></a>

### Named statement (Sections over $`\mathbb{C}[\varepsilon]`$)

On a first-order deformation $`Z`$ of $`C`$, a line bundle $`A_\varepsilon`$ extending $`A`$ fits in
$`0 \to A \to A_\varepsilon \to A \to 0`$ (multiplication by $`\varepsilon`$; $`Z`$ is flat over
$`\mathbb{C}[\varepsilon]`$). Hence $`h^0(A_\varepsilon) \le 2h^0(A)`$, and with the strata, $`A`$ extends
with all its sections.

> **Named statement**, not yet proved.

<details><summary>Lean: <code>AbelianPetri.EpsSequence</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c89d6c023ee13b880f92e588f5c794305f5dd19c/AbelianPetri/SardUniversal.lean#L202">SardUniversal.lean:202</a>)</summary>

```lean
def EpsSequence : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (t : Γ(L, ⊤)) (v : EmbeddedFirstOrder X L t)
    (Aε : v.Z.Modules), Stacks.Ample.IsInvertibleModule v.Z Aε →
    ∃ S : ShortComplex v.Z.Modules, S.ShortExact ∧ Nonempty (S.X₂ ≅ Aε) ∧
      Nonempty (S.X₁ ≅ (Scheme.Modules.pushforward v.j).obj ((Scheme.Modules.pullback v.j).obj Aε)) ∧
      Nonempty (S.X₃ ≅ (Scheme.Modules.pushforward v.j).obj ((Scheme.Modules.pullback v.j).obj Aε))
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

<details><summary>Lean: <code>AbelianPetri.Pareschi18Split</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/c89d6c023ee13b880f92e588f5c794305f5dd19c/AbelianPetri/InfinitesimalProof.lean#L152">InfinitesimalProof.lean:152</a>)</summary>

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
*Generated from [AbelianPetri@c89d6c02](https://github.com/marcellop71/AbelianPetri/tree/c89d6c023ee13b880f92e588f5c794305f5dd19c) by `wiki/build.py`. Do not edit here: edit `wiki/pages/` in the repository.*
