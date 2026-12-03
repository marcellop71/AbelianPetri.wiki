# Results

The results the proof is made of, by part of the thesis. Classical statements with their exact
Lean hypotheses are in the [Catalogue](Catalogue).

## The abelian surface

<a id="r-chih0"></a>

### Lemma (χ(L) = h⁰(L))

For $`L`$ ample, $`H^i(X, L) = 0`$ for $`i > 0`$, so $`\chi(L) = h^0(L)`$: Serre duality,
$`K_X \cong \mathcal{O}_X`$ and Kodaira vanishing.

> **Proved.**
>
> CA: `chi_eq_h0`: `5X3L2N9JPSe5tkM7ChPRJjv58tQTqjWyx1DzL3La72xn` (proved)

<details><summary>Lean: <code>AbelianPetri.chi_eq_h0</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/Kodaira.lean#L68">Kodaira.lean:68</a>)</summary>

```lean
theorem chi_eq_h0 (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) :
    chi X L = Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0)
```

</details>

<a id="r-chi"></a>

### Lemma (The Euler characteristic of the structure sheaf)

$`\chi(\mathcal{O}_X) = 2 - h^1(\mathcal{O}_X)`$ and $`h^1(\mathcal{O}_X) \le 2`$; so $`\chi(\mathcal{O}_X) = 0`$ if and
only if $`h^1(\mathcal{O}_X) \ge 2`$.

$`h^0(\mathcal{O}_X) = 1`$ ($`X`$ is integral and proper over $`\mathbb{C}`$). Serre duality with
$`K_X \cong \mathcal{O}_X`$ and $`\mathcal{O}_X^{-1} \cong \mathcal{O}_X`$ gives
$`h^i(\mathcal{O}_X) = h^{2-i}(\mathcal{O}_X)`$, hence $`h^2(\mathcal{O}_X) = 1`$ and
$`h^i(\mathcal{O}_X) = 0`$ for $`i \ge 3`$. Hodge symmetry in degree one (MMP) bounds
$`h^1(\mathcal{O}_X) \le h^0(\Omega^1_X)`$, and $`\Omega^1_X \cong \mathcal{O}_X^2`$ gives
$`h^0(\Omega^1_X) = 2`$.

> **Proved from** [The Euler characteristic of the structure sheaf](Results#chi).
>
> CA: `chi_unit_eq`: `Cbo3VkGBsAH4WL3ioJr1KGF175jFGTSTrUYv33LiJwaG` (proved); `hi_unit_one_le_two`: `HqohFgthu2NcSn8MXjsn5HYUFNCccKKn8ftkKBYas7U6` (proved); `chiStructureZero_iff`: `GEQMAMY9Wt5pTyY7kaTjVx7fiePspCidn3qZ8aQs1WDN` (proved)

<details><summary>Lean: <code>AbelianPetri.chi_unit_eq</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/StructureChi.lean#L103">StructureChi.lean:103</a>)</summary>

```lean
theorem chi_unit_eq :
    chi X (structureModule X.left) = 2 - hi X (structureModule X.left) 1
```

</details>
<details><summary>Lean: <code>AbelianPetri.hi_unit_one_le_two</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/StructureChi.lean#L179">StructureChi.lean:179</a>)</summary>

```lean
theorem hi_unit_one_le_two : hi X (structureModule X.left) 1 ≤ 2
```

</details>
<details><summary>Lean: <code>AbelianPetri.chiStructureZero_iff</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/StructureChi.lean#L198">StructureChi.lean:198</a>)</summary>

```lean
theorem chiStructureZero_iff : ChiStructureZero X ↔ H1StructureTwo X
```

</details>

<a id="chi"></a>

### Theorem (The Euler characteristic of the structure sheaf)

$`h^1(\mathcal{O}_X) = 2`$ and $`\chi(\mathcal{O}_X) = 0`$.

By [above](Results#r-chi) it is enough that $`h^1(\mathcal{O}_X) \ge h^0(\Omega^1_X)`$, which holds on
every smooth projective surface: the de Rham classes of holomorphic one-forms span
$`W \subseteq H^1(X^{an}; \mathbb{C})`$ with $`\dim W \ge h^0(\Omega^1_X)`$ and
$`W \cap \overline{W} = 0`$ (MMP, degree-one Hodge decomposition), so
$`2h^0(\Omega^1_X) \le b_1 = h^0(\Omega^1_X) + h^1(\mathcal{O}_X)`$.

> **Proved.**
>
> CA: `OpenChiStructureZero`: `5DFxa48LkbpYD33aDHJ9xDLwWp5rFqBo3vHZh9HpMXwC` (proved); `chiStructureZero`: `FXmCttEyPU18Eux4KoVtAjMJgJduhEFp5KgKPpqFuJjp` (proved); `finrank_differentials_le_finrank_unit_one_of_surface`: `4pEBoVug4C1WeSCiw2LWxQUfS9LAiDcc5bqWK3o7dS8a` (proved)

<details><summary>Lean: <code>AbelianPetri.ChiStructureZero</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/Trivial.lean#L28">Trivial.lean:28</a>)</summary>

```lean
def ChiStructureZero (X : Over (Spec (.of ℂ))) : Prop :=
  chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0
```

</details>
<details><summary>Lean: <code>AbelianPetri.chiStructureZero</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/HodgeSymmetry.lean#L118">HodgeSymmetry.lean:118</a>)</summary>

```lean
theorem chiStructureZero (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) : ChiStructureZero X
```

</details>
<details><summary>Lean: <code>AbelianPetri.finrank_differentials_le_finrank_unit_one_of_surface</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/HodgeSymmetry.lean#L43">HodgeSymmetry.lean:43</a>)</summary>

```lean
theorem finrank_differentials_le_finrank_unit_one_of_surface
    {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProjectiveVariety ℂ (X ↘ Spec (.of ℂ))]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of ℂ))] :
    Module.finrank ℂ (cohomologyOverField ℂ (X ↘ Spec (.of ℂ))
        (Scheme.Hom.relativeDifferentials (X ↘ Spec (.of ℂ))) 0) ≤
      Module.finrank ℂ (cohomologyOverField ℂ (X ↘ Spec (.of ℂ))
        (SheafOfModules.unit X.ringCatSheaf) 1)
```

</details>

<a id="r-adj"></a>

### Lemma (Adjunction)

Every smooth $`C_t`$, $`t \ne 0`$, is a connected curve of genus $`n+1`$: connected by Stacks 0FD9,
hence integral of dimension one, and

```math
\chi(\mathcal{O}_C) = \chi(\mathcal{O}_X) - \chi(L^{-1}) = -n = 1 - g.
```

> **Proved from** [The Euler characteristic of the structure sheaf](Results#chi).
>
> CA: `Adjunction`: `4NoqPdGLXf1z3wHFFoe4oPWJvCZR6kpRDvZSPK1RNGzA` (definition); `adjunction_of`: `9t7yZFvAcmunX4RiuLTgUtwQtXCkxAZTyEZHaXTfbyTT` (proved)

<details><summary>Lean: <code>AbelianPetri.Adjunction</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/NoLineBundle.lean#L43">NoLineBundle.lean:43</a>)</summary>

```lean
def Adjunction : Prop :=
  ∀ t : Γ(L, ⊤), t ≠ 0 → Smooth (curveOf X L t) → IsSmoothCurveOfGenus X L t (n + 1)
```

</details>
<details><summary>Lean: <code>AbelianPetri.adjunction_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/CurveGenus.lean#L70">CurveGenus.lean:70</a>)</summary>

```lean
theorem adjunction_of (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hO : ChiStructureZero X) (hχ : chi X L = n) : Adjunction X L n
```

</details>

<a id="r-curvedeg"></a>

### Lemma (Degree on the curve)

$`\chi(L|_C) - \chi(\mathcal{O}_C) = 2\chi(L)`$, from $`\chi(L^{-1}) = \chi(L)`$ (Serre duality) and the
sequences

```math
0 \to \mathcal{O}_X \to L \to L|_C \to 0, \qquad 0 \to L^{-1} \to \mathcal{O}_X \to \mathcal{O}_C \to 0.
```

> **Proved from** [The Euler characteristic of the structure sheaf](Results#chi).
>
> CA: `CurveDegree`: `C1p8qNSUM9JZzbMfVUYhGjVLsJMYripXPrmQsyLnaTJa` (definition); `curveDegree_of`: `8mR4oc7HmNmstXBqqNZJDXfGPi21NMD2etJFCP7d9Jx2` (proved)

<details><summary>Lean: <code>AbelianPetri.CurveDegree</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/PushedDegree.lean#L110">PushedDegree.lean:110</a>)</summary>

```lean
def CurveDegree (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme],
    chiOn (curveOf X L t) ((Scheme.Modules.pullback (curveι L t)).obj L) -
      chiOn (curveOf X L t) (SheafOfModules.unit
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf) =
      2 * chi X L
```

</details>
<details><summary>Lean: <code>AbelianPetri.curveDegree_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/SurfaceDuality.lean#L137">SurfaceDuality.lean:137</a>)</summary>

```lean
theorem curveDegree_of (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (hχ : ChiStructureZero X) : CurveDegree X L
```

</details>

<a id="r-bundle"></a>

### Lemma (Serre duality for vector bundles)

For a vector bundle $`F`$ on $`X`$: $`h^i(F) = h^{2-i}(F^\vee)`$, so $`\chi(F^\vee) = \chi(F)`$. The dual of a
coherent sheaf on $`X`$ is a vector bundle; in particular $`E_{C,A} = (E^\vee_{C,A})^\vee`$ is one.

The perfect Serre pairing $`H^{2-i}(\omega_X \otimes F^\vee) \times H^i(F) \to \mathbb{C}`$ (Stacks) and
$`\omega_X \cong \bigwedge^2 \Omega_X \cong \mathcal{O}_X`$. A dual of a coherent sheaf is coherent and
reflexive, and on a regular surface reflexive coherent sheaves are locally free (Stacks 0B3N).

> **Proved.**
>
> CA: `finrank_dual_eq`: `FJ7PgLCkYkXdT8crTigZyT463zwPqwa4earMDg6EuLQm` (proved); `chi_dual_eq`: `2a11gM9mjVHAaVfeg3nzZ2RGyRn2CaCPCRT8RexNFJpu` (proved); `isFiniteLocallyFree_lmE`: `FaDmqbeao7ZMwwGWovsTAxaGADhoiggziduah5AUX3yK` (proved)

<details><summary>Lean: <code>AbelianPetri.finrank_dual_eq</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/BundleDuality.lean#L35">BundleDuality.lean:35</a>)</summary>

```lean
theorem finrank_dual_eq (F : X.left.Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F) (i : ℤ) :
    (if 0 ≤ i then Module.finrank ℂ (cohomologyOverField ℂ X.hom F i.toNat) else 0) =
      if 0 ≤ 2 - i then
        Module.finrank ℂ (cohomologyOverField ℂ X.hom (Stacks.Duality.dualModule F) (2 - i).toNat)
      else 0
```

</details>
<details><summary>Lean: <code>AbelianPetri.chi_dual_eq</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/BundleDuality.lean#L82">BundleDuality.lean:82</a>)</summary>

```lean
theorem chi_dual_eq (F : X.left.Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F) :
    chi X (Stacks.Duality.dualModule F) = chi X F
```

</details>
<details><summary>Lean: <code>AbelianPetri.isFiniteLocallyFree_lmE</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/BundleDuality.lean#L122">BundleDuality.lean:122</a>)</summary>

```lean
theorem isFiniteLocallyFree_lmE {M : X.left.Modules} {h : ℕ} (s : Fin h → M.sections)
    (hc : (lmDual M s).IsCoherent) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (lmE M s)
```

</details>

<a id="div"></a>

### Theorem (Degrees are divisible)

If $`\mathrm{Pic}\,X = \mathbb{Z}H + \mathrm{Pic}^0 X`$, then $`c_1(F) \cdot H \in 2\chi(H)\,\mathbb{Z}`$ for every
coherent $`F`$.

Classes in $`\mathrm{Pic}^0`$ are numerically trivial (theorem of the cube: $`[2]^*p = 2p`$,
$`[-1]^*p = -p`$, $`\deg [2] = 16`$), and $`H \cdot H = 2\chi(H)`$ since $`\chi(\mathcal{O}_X) = 0`$. An
integral curve is a Cartier divisor (the local rings are factorial), a sheaf of rank $`0`$ has
$`c_1 \cdot H = \sum m_Z (H \cdot Z)`$, and dévissage reduces every coherent sheaf to these.

> **Proved.**
>
> CA: `OpenDegreeDivisible`: `ETWnFtJzczG3Lw16pQmfz2XQL16Nk9hSpBifxB6WdKM1` (proved); `degreeDivisible`: `Fcf4d1JawyRU6nnWPrQSCwbVmcrh13FJBcz11hTBMhqV` (proved)

<details><summary>Lean: <code>AbelianPetri.DegreeDivisible</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/Stability.lean#L28">Stability.lean:28</a>)</summary>

```lean
def DegreeDivisible : Prop :=
  ∀ G : X.left.Modules, G.IsCoherent → 2 * chi X L ∣ degH X L G
```

</details>
<details><summary>Lean: <code>AbelianPetri.degreeDivisible</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/DegreeDivisibleProof.lean#L692">DegreeDivisibleProof.lean:692</a>)</summary>

```lean
theorem degreeDivisible (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (n : ℕ) (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) :
    DegreeDivisible X L
```

</details>

<a id="r-torsion"></a>

### Lemma (Torsion sheaves have non-negative degree)

A coherent sheaf of rank $`0`$ has $`c_1 \cdot H \ge 0`$: on a support of dimension one,
$`c_1 \cdot H = \sum_Z m_Z (L \cdot Z)`$ (Stacks 0BEN) and $`L \cdot Z > 0`$ (Stacks 0BEV).

> **Proved.**
>
> CA: `TorsionDegreeNonneg`: `C1p8qNSUM9JZzbMfVUYhGjVLsJMYripXPrmQsyLnaTJa` (definition); `torsionDegreeNonneg`: `CAnEseQBxiS9FpN2VG9ALEQgTFseagNrd4ao5by2pYHW` (proved)

<details><summary>Lean: <code>AbelianPetri.TorsionDegreeNonneg</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/SameRank.lean#L57">SameRank.lean:57</a>)</summary>

```lean
def TorsionDegreeNonneg : Prop :=
  ∀ Q : X.left.Modules, Q.IsCoherent → rk X Q = 0 → 0 ≤ degH X L Q
```

</details>
<details><summary>Lean: <code>AbelianPetri.torsionDegreeNonneg</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/TorsionDegree.lean#L139">TorsionDegree.lean:139</a>)</summary>

```lean
theorem torsionDegreeNonneg [IsProper X.hom] [IsLocallyNoetherian X.left]
    (hdimX : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L) :
    TorsionDegreeNonneg X L
```

</details>

<a id="r-monoend"></a>

### Lemma (Injective endomorphisms)

An injective endomorphism of a coherent sheaf on $`X`$ is an isomorphism: its cokernel $`Q`$ has
$`\chi(Q \otimes L^m) = 0`$ for every $`m`$, and such a $`Q`$ is zero.

> **Proved.**
>
> CA: `MonoEndIsIso`: `HB69xmkP1QcNRUHrQr2gMTKbE76f7CV4frp6MYJvJjE6` (definition); `monoEndIsIso`: `5F7mkdKhmPS868NCS6fkFyFXXRKBKe9VfUmoyLovqVJe` (proved)

<details><summary>Lean: <code>AbelianPetri.MonoEndIsIso</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/StableSimple.lean#L69">StableSimple.lean:69</a>)</summary>

```lean
def MonoEndIsIso (X : Over (Spec (.of ℂ))) : Prop :=
  ∀ F : X.left.Modules, F.IsCoherent → ∀ e : F ⟶ F, Mono e → IsIso e
```

</details>
<details><summary>Lean: <code>AbelianPetri.monoEndIsIso</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/MonoEnd.lean#L182">MonoEnd.lean:182</a>)</summary>

```lean
theorem monoEndIsIso [IsProper X.hom] (hdimX : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) : MonoEndIsIso X
```

</details>

<a id="r-simple"></a>

### Lemma (Stable sheaves are simple)

A nonzero endomorphism of a $`\mu_H`$-stable sheaf is an isomorphism.

> **Proved from** [Injective endomorphisms](Results#r-monoend).
>
> CA: `StableIsSimple`: `C1p8qNSUM9JZzbMfVUYhGjVLsJMYripXPrmQsyLnaTJa` (definition); `stableIsSimple_of`: `Fq4q2unhdk5g95CQAZbD8s3a7y45uffJDfCEE9bGvVmx` (proved)

<details><summary>Lean: <code>AbelianPetri.StableIsSimple</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/HomFromKernels.lean#L112">HomFromKernels.lean:112</a>)</summary>

```lean
def StableIsSimple : Prop :=
  ∀ (F : X.left.Modules), IsMuStable X L F → ∀ e : F ⟶ F, e ≠ 0 → IsIso e
```

</details>
<details><summary>Lean: <code>AbelianPetri.stableIsSimple_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/StableSimple.lean#L115">StableSimple.lean:115</a>)</summary>

```lean
theorem stableIsSimple_of [IsProper X.hom] [IsLocallyNoetherian X.left] (hM : MonoEndIsIso X) :
    StableIsSimple X L
```

</details>

<a id="r-trivial"></a>

### Lemma (Trivial sheaves are semistable)

A subsheaf of $`\mathcal{O}_X^m`$ has $`c_1 \cdot H \le 0`$.

> **Proved from** [Torsion sheaves have non-negative degree](Results#r-torsion), [The Euler characteristic of the structure sheaf](Results#chi).
>
> CA: `TrivialSemistable`: `C1p8qNSUM9JZzbMfVUYhGjVLsJMYripXPrmQsyLnaTJa` (definition); `trivialSemistable_of`: `949FfJP5RMnvia1zkEtgptkjAFNqBJpbpJXVGWjhi1Fq` (proved)

<details><summary>Lean: <code>AbelianPetri.TrivialSemistable</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/NoFlat.lean#L57">NoFlat.lean:57</a>)</summary>

```lean
def TrivialSemistable : Prop :=
  ∀ (m : ℕ) (G : X.left.Modules) (ι : G ⟶ trivialSheaf X.left m), Mono ι → G.IsCoherent →
    degH X L G ≤ 0
```

</details>
<details><summary>Lean: <code>AbelianPetri.trivialSemistable_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/TrivialSemistable.lean#L103">TrivialSemistable.lean:103</a>)</summary>

```lean
theorem trivialSemistable_of [IsProper X.hom] [IsLocallyNoetherian X.left]
    (hT : TorsionDegreeNonneg X L) (hO : ChiStructureZero X) (hU : UnitTorsionFree X) :
    TrivialSemistable X L
```

</details>

<a id="flat"></a>

### Theorem (Flat subsheaves of trivial sheaves)

A subsheaf $`G \subseteq \mathcal{O}_X^m`$ with $`c_1(G) \cdot H = 0`$ lies in a trivial subsheaf
$`\mathcal{O}_X^k \subseteq \mathcal{O}_X^m`$ with $`k = \operatorname{rk} G`$.

By induction on $`m`$ along the first coordinate: the kernel and the image of the projection both
have degree $`0`$, since $`\mathcal{O}_X^m`$ is semistable. The base case is a Hartogs statement: an
ideal $`I \subseteq \mathcal{O}_X`$ of degree $`0`$ has $`\mathcal{O}_X / I`$ supported on finitely many
points, where $`X`$ has depth $`2`$, so every map $`I \to \mathcal{O}_X`$ extends to $`\mathcal{O}_X`$.

> **Proved from** [The Euler characteristic of the structure sheaf](Results#chi).
>
> CA: `OpenFlatInTrivial`: `DjC6ytQuwvEs6CAji8ZThQH79cyvtD53SGKGNhif2Qsq` (proved); `flatInTrivial`: `HNzo1JWKpXXFfvUj6tqTZShZzrKbpJ3ba3iWq5U9w2gU` (proved); `hartogsUnit`: `F6nD3rUdEN69fqLG9ayX26dPFXCSBMqEWpD5yE6v1dcw` (proved)

<details><summary>Lean: <code>AbelianPetri.FlatInTrivial</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/NoFlat.lean#L62">NoFlat.lean:62</a>)</summary>

```lean
def FlatInTrivial : Prop :=
  ∀ (m : ℕ) (G : X.left.Modules) (ι : G ⟶ trivialSheaf X.left m), Mono ι → G.IsCoherent →
    degH X L G = 0 →
    ∃ (k : ℕ) (j : trivialSheaf X.left k ⟶ trivialSheaf X.left m) (g : G ⟶ trivialSheaf X.left k),
      g ≫ j = ι ∧ k = rk X G
```

</details>
<details><summary>Lean: <code>AbelianPetri.flatInTrivial</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/FlatInTrivialProof.lean#L487">FlatInTrivialProof.lean:487</a>)</summary>

```lean
theorem flatInTrivial [IsProper X.hom] [IsLocallyNoetherian X.left] [IsNormal X.left]
    (hdimX : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
    (hO : ChiStructureZero X) : FlatInTrivial X L
```

</details>
<details><summary>Lean: <code>AbelianPetri.hartogsUnit</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/FlatInTrivialProof.lean#L453">FlatInTrivialProof.lean:453</a>)</summary>

```lean
theorem hartogsUnit [IsProper X.hom] [IsLocallyNoetherian X.left] [IsNormal X.left]
    (hdimX : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
    (hO : ChiStructureZero X) : HartogsUnit X L
```

</details>

## Curves

<a id="r-gen"></a>

### Lemma (A base-point-free divisor generates its line bundle)

For $`D`$ base point free on a smooth projective curve $`C`$, every stalk of $`\mathcal{O}_C(D)`$ is
generated by the germ of one global section. At a closed point $`x`$ this is the section with the
least order allowed at $`x`$; at the generic point, any nonzero section.

> **Proved.**
>
> CA: `exists_section_span_germ_eq_top`: `BiLR47D7Bgh8r7myL4UkEaQTsmzSH42icKEcH4HjpMvN` (proved)

<details><summary>Lean: <code>AbelianPetri.exists_section_span_germ_eq_top</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/CurveGeneration.lean#L118">CurveGeneration.lean:118</a>)</summary>

```lean
theorem exists_section_span_germ_eq_top {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [IsProper g]
    [Smooth g] [IsCurve ℂ g] [IsLocallyNoetherian C] (D : ClosedPoint C →₀ ℤ)
    (hD : IsBasePointFree g D) (y : C) :
    ∃ τ : Γ(divisorSheaf g D, ⊤),
      Submodule.span (C.presheaf.stalk y) {(divisorSheaf g D).presheaf.germ ⊤ y trivial τ} = ⊤
```

</details>

<a id="r-evalepi"></a>

### Lemma (The evaluation map is onto)

For $`A = \mathcal{O}_C(D)`$ base point free on a smooth $`C \in |L|`$, $`h = h^0(A) > 0`$, and the
sections of a basis of $`H^0(C, A)`$ define a surjection $`\mathcal{O}_X^h \to i_*A`$.

Off $`C`$ the stalks of $`i_*A`$ are zero; at $`i(z)`$ the stalk is $`A_z`$, generated by one global section
([above](Results#r-gen)), which is a combination of the basis. $`\dim H^0(C, A) = \dim L(D)`$ through
the coordinate of a meromorphic section.

> **Proved.**
>
> CA: `exists_epi_evalMap`: `9ngBvz4L2Wd1ou3YAs2oGC26jBXSirVdacFhhBNnhCbR` (proved)

<details><summary>Lean: <code>AbelianPetri.exists_epi_evalMap</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/EvalEpi.lean#L161">EvalEpi.lean:161</a>)</summary>

```lean
theorem exists_epi_evalMap {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hD : IsBasePointFree (curveOf X L t) D) :
    0 < h0 (curveOf X L t) D ∧
      ∃ s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections,
        Epi (evalMap _ s) ∧ ∀ c : Fin (h0 (curveOf X L t) D) → ℂ,
          ∑ j, globalAlgebraMap (curveOf X L t) (c j) •
            (show Γ(divisorSheaf (curveOf X L t) D, ⊤) from (s j).eval (op ⊤)) = 0 → c = 0
```

</details>

<a id="r-quot"></a>

### Lemma (Quotients on the curve)

The quotient of $`i_*A`$ by a nonzero subsheaf has support of dimension $`\le 0`$.

> **Proved.**
>
> CA: `CurveQuotientZeroDim`: `C1p8qNSUM9JZzbMfVUYhGjVLsJMYripXPrmQsyLnaTJa` (definition); `curveQuotientZeroDim`: `GL6VxLjMMYdtrpKPz7xALjvaVieW1pah1qj1CgRuRzvq` (proved)

<details><summary>Lean: <code>AbelianPetri.CurveQuotientZeroDim</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/CurveQuotient.lean#L30">CurveQuotient.lean:30</a>)</summary>

```lean
def CurveQuotientZeroDim (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (Q : X.left.Modules) (ι : Q ⟶ pushedLineBundle L t D), Mono ι → Q.IsCoherent →
    ¬ IsZero Q → topologicalKrullDim (SheafOfModules.supp (cokernel ι)) ≤ 0
```

</details>
<details><summary>Lean: <code>AbelianPetri.curveQuotientZeroDim</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/CurveQuotientZero.lean#L138">CurveQuotientZero.lean:138</a>)</summary>

```lean
theorem curveQuotientZeroDim (X : Over (Spec (.of ℂ))) [IsIntegral X.left]
    [IsLocallyNoetherian X.left] (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] : CurveQuotientZeroDim X L
```

</details>

<a id="r-basecase"></a>

### Lemma (Reduction to the base case)

On a curve of genus $`n+1`$, if the Petri map is injective for every base-point-free $`D`$ with
$`h^0(D) \ge 2`$ and $`\deg D < n`$, it is injective for every $`A`$ with $`h^0(A) = r + 1`$ and degree
$`d \ne g - 1`$.

> **Proved.**
>
> CA: `petri_of_base_case`: `DUf8Y7cbEDFBTsxP7DeQQqQhmtFMtbzvSVGg5QhNHKZk` (proved)

<details><summary>Lean: <code>AbelianPetri.petri_of_base_case</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/Curves.lean#L184">Curves.lean:184</a>)</summary>

```lean
theorem petri_of_base_case {C : Scheme.{0}} (f : C ⟶ Spec (.of ℂ)) [IsProper f] [Smooth f]
    [IsCurve ℂ f] [IsLocallyNoetherian C] (n : ℕ) (hBPR : BasePointRemoval)
    (hfin : RRSpaceFinite) (hg : genus f = n + 1)
    (hbase : ∀ D K : ClosedPoint C →₀ ℤ, IsCanonicalDivisor f K → IsBasePointFree f D →
      2 ≤ h0 f D → divDeg D < n → Function.Injective (petriMap f D K)) :
    ∀ r d : ℕ, 1 ≤ r → d ≠ n → PetriCondition f r d
```

</details>

## Chapter 2: the Lazarsfeld–Mukai sheaf and Bogomolov

<a id="gen"></a>

### Theorem (Global generation by a basis (Costruzione, p. 8))

For $`A = \mathcal{O}_C(D)`$ base point free on a smooth $`C \in |L|`$: $`h = h^0(A) > 0`$, and a basis
of $`H^0(C, A)`$ gives a surjection $`\mathcal{O}_X^h \to i_*A`$ whose kernel $`E^\vee_{C,A}`$ has
$`H^0(E^\vee_{C,A}) = 0`$.

Surjectivity is [above](Results#r-evalepi). A global section of $`E^\vee_{C,A}`$ is a map
$`u : \mathcal{O}_X \to \mathcal{O}_X^h`$ killed by the evaluation; its coordinates lie in
$`H^0(\mathcal{O}_X) = \mathbb{C}`$ and give a linear relation among the basis, so they are zero.

> **Proved.**
>
> CA: `OpenLMGeneration`: `35KzbdJxz9S1h8eLi778QWiivsqYcdh6YTBPyytZsM7s` (proved); `lmGeneration`: `8xmFAsghP714mTim2q2mYDPCkSAjzDuBDc1ZCjGvYMYf` (proved)

<details><summary>Lean: <code>AbelianPetri.LMGeneration</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/LMKernel.lean#L70">LMKernel.lean:70</a>)</summary>

```lean
def LMGeneration : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsBasePointFree (curveOf X L t) D →
    0 < h0 (curveOf X L t) D ∧
      ∃ s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections, IsLMData L t D s
```

</details>
<details><summary>Lean: <code>AbelianPetri.lmGeneration</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/LMGenerationProof.lean#L141">LMGenerationProof.lean:141</a>)</summary>

```lean
theorem lmGeneration : LMGeneration X L
```

</details>

<a id="lmstab"></a>

### Theorem (Prop. 2.1: $`E`$ is stable)

$`E_{C,A}`$ is $`\mu_H`$-stable.

$`E^\vee_{C,A}`$ is stable: a subsheaf $`G`$ with $`c_1(G) \cdot H \ge 0`$ would be flat (degrees are [divisible](#div)) and, by the
result [above](#flat), give global sections of $`E^\vee`$, which has none. The dual of a stable vector
bundle $`F`$ is stable: for $`G \subseteq F^\vee`$ of rank $`0 < r < \operatorname{rk} F`$ the map
$`F \to G^\vee`$ has image $`Q`$ of rank $`r`$ and kernel $`K`$, and
$`c_1(G) \cdot H \le -c_1(Q) \cdot H = c_1(K) \cdot H - c_1(F) \cdot H`$ with $`\mu(K) < \mu(F)`$.

> **Proved from** [Degrees are divisible](Results#div), [Flat subsheaves of trivial sheaves](Results#flat).
>
> CA: `OpenLMStability`: `2PiLquc8oTsRixXtfkjjEKzjKsM4HNLiGyjrWTa3YhVE` (proved); `lmStability_of`: `969KmT6G2Nqr1YFYjJHeyEpd43DaSQMRvJjBo6DzvtYS` (proved); `isMuStable_dualSheaf`: `6Jv8XccisEd5rxoFywxkMTasnqrGaDSre2t7h9XhVAfH` (proved)

<details><summary>Lean: <code>AbelianPetri.LMStability</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/LMStable.lean#L28">LMStable.lean:28</a>)</summary>

```lean
def LMStability (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left] (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsBasePointFree (curveOf X L t) D → IsLMData L t D s → IsMuStable X L (lmE _ s)
```

</details>
<details><summary>Lean: <code>AbelianPetri.lmStability_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/LMStabilityProof.lean#L215">LMStabilityProof.lean:215</a>)</summary>

```lean
theorem lmStability_of (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (hpos : 0 < chi X L) (hdiv : DegreeDivisible X L) (hflat : FlatInTrivial X L) :
    LMStability X L
```

</details>
<details><summary>Lean: <code>AbelianPetri.isMuStable_dualSheaf</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/LMStabilityProof.lean#L66">LMStabilityProof.lean:66</a>)</summary>

```lean
theorem isMuStable_dualSheaf (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (t : Γ(L, ⊤)) (ht : t ≠ 0) (F : X.left.Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F)
    (hS : IsMuStable X L F) : IsMuStable X L (dualSheaf F)
```

</details>

<a id="lminv"></a>

### Lemma (The invariants of $`E`$ (Prop. 2.1))

$`E^\vee_{C,A}`$ is a vector bundle, of rank $`h^0(A)`$, with $`c_1 \cdot H = -2n`$ and $`\chi = n - \deg A`$;
so $`E_{C,A}`$ has rank $`h^0(A)`$, $`c_1 \cdot H = 2n = 2\chi(L)`$ and $`\chi = n - \deg A`$.

At a point of $`C`$ with local equation $`f`$, $`E^\vee`$ is the kernel of a surjection
$`R^h \to R/(f)`$, which is free of rank $`h`$ after a change of coordinates; off $`C`$ it is $`R^h`$.
Dualising a vector bundle keeps rank and $`\chi`$ (Serre duality, $`K_X \cong \mathcal{O}_X`$) and
negates $`c_1 \cdot H`$: tensoring the sequences of $`C`$ with $`W`$ gives
$`\chi(W \otimes L) + \chi(W \otimes L^{-1}) - 2\chi(W) = 2\operatorname{rk}(W)\chi(L)`$.

> **Proved from** [Prop. 2.1: $`E`$ is stable](Results#lmstab), [The Euler characteristic of the structure sheaf](Results#chi).
>
> CA: `lmStableE_of`: `5pmQezN2J61XDurSwGSy5PAZHzH23SvXdZHQ9D7DjNen` (proved); `lmDual_invariants`: `2jJtwE2v2tibsARJzJ5LxaFh38KfKc3ag2BpGpb5bYzY` (proved); `isFiniteLocallyFree_lmDual`: `AqweKooy8f3uKS6kE6G5KvhkdgptT5SQ6ar6Z2gF8hE9` (proved); `degH_dual`: `EWsz8HGpisGU6xnjrmoQW14qNE8b8EZ5t6YRniDHSHqt` (proved)

<details><summary>Lean: <code>AbelianPetri.lmStableE_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/LMStable.lean#L38">LMStable.lean:38</a>)</summary>

```lean
theorem lmStableE_of (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hχ : chi X L = n) (hS : LMStability X L) : LMStableE X L n
```

</details>
<details><summary>Lean: <code>AbelianPetri.lmDual_invariants</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/LMDualFree.lean#L381">LMDualFree.lean:381</a>)</summary>

```lean
theorem lmDual_invariants (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hχ : chi X L = n) (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ) (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hepi : Epi (evalMap _ s)) :
    rk X (lmDual _ s) = h0 (curveOf X L t) D ∧ degH X L (lmDual _ s) = -(2 * n : ℤ) ∧
      chi X (lmDual _ s) = n - divDeg D
```

</details>
<details><summary>Lean: <code>AbelianPetri.isFiniteLocallyFree_lmDual</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/LMDualFree.lean#L331">LMDualFree.lean:331</a>)</summary>

```lean
theorem isFiniteLocallyFree_lmDual {X : Over (Spec (.of ℂ))} [IsIntegral X.left]
    [IsLocallyNoetherian X.left] (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (t : Γ(L, ⊤)) (ht : t ≠ 0)
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ) {h : ℕ} (s : Fin h → (pushedLineBundle L t D).sections) (hepi : Epi (evalMap _ s)) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (R
```

</details>
<details><summary>Lean: <code>AbelianPetri.degH_dual</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/DegDual.lean#L284">DegDual.lean:284</a>)</summary>

```lean
theorem degH_dual (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (hχ : ChiStructureZero X) (t : Γ(L, ⊤)) (ht : t ≠ 0) (F : X.left.Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F) :
    degH X L (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf F) = - degH X L F
```

</details>

<a id="chiend"></a>

### Theorem (Riemann–Roch for $`\mathrm{End}\,F`$)

For a $`\mu_H`$-stable vector bundle $`F`$ of rank $`r`$:
$`\chi(F^\vee \otimes F) = 2r\chi(F) - (c_1(F) \cdot H)^2 / H^2`$.

Without $`\mathrm{ch}_2`$: the defect $`T(E, G) = \chi(E \otimes G) - \operatorname{rk} E\,\chi(G) - \operatorname{rk} G\,\chi(E)`$ satisfies $`T(F, G) = T(\det F, G)`$ for every coherent $`G`$, by
dévissage of $`G`$ down to curves and points, where it is Riemann–Roch on a curve. Hence
$`T(F^\vee, F) = T(\det F, \det F^\vee) = -(c_1(F) \cdot H)^2 / H^2`$ since $`\mathrm{NS}(X) = \mathbb{Z}H`$.

> **Proved.**
>
> CA: `OpenChiEndFormula`: `6nFqTJzr633rSMNP1CYL1cpQv79PVT474F5vMmcYHf5R` (proved); `chiEndFormula`: `2hsGBJE3xCzKKo3HcWtZqU8Bb3VbPJBjk6cpE96ek43p` (proved)

<details><summary>Lean: <code>AbelianPetri.ChiEndFormula</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/BogomolovProof.lean#L572">BogomolovProof.lean:572</a>)</summary>

```lean
def ChiEndFormula : Prop :=
  ∀ F : X.left.Modules, AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F →
    IsMuStable X L F →
    (chi X (endSheaf X F) : ℚ) =
      2 * (rk X F : ℚ) * (chi X F : ℚ) - (degH X L F : ℚ) ^ 2 / (2 * (chi X L : ℚ))
```

</details>
<details><summary>Lean: <code>AbelianPetri.chiEndFormula</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/ChiEndProof.lean#L450">ChiEndProof.lean:450</a>)</summary>

```lean
theorem chiEndFormula (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (n : ℕ) (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) :
    Bogo.ChiEndFormula X L
```

</details>
<details><summary>Lean: <code>AbelianPetri.detCore</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/ChiEndProof.lean#L204">ChiEndProof.lean:204</a>)</summary>

```lean
theorem detCore [IsProper X.hom] (hdim : topologicalKrullDim X.left = 2) (F : X.left.Modules)
    (r : ℕ) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F r] (G : X.left.Modules)
    (hG : G.IsCoherent) : defect X F r G = defect X (det F r) 1 G
```

</details>

<a id="bog"></a>

### Theorem (Bogomolov's inequality)

By [Riemann–Roch for $`\mathrm{End}\,F`$](#chiend), $`\lambda(F) \ge 0`$ for every
$`\mu_H`$-semistable $`F`$.

A semistable sheaf has a filtration by saturated subsheaves with stable quotients of the same
slope, and $`\lambda / \operatorname{rk}`$ adds up along it; for a stable $`F`$, $`F^{\vee\vee}`$ is a stable
vector bundle with $`F^{\vee\vee}/F`$ of finite support, so $`\lambda(F^{\vee\vee}) \le \lambda(F)`$. For a
stable vector bundle $`h^0(\mathrm{End}\,F) = 1`$ ($`F`$ is simple), $`h^2(\mathrm{End}\,F) = 1`$ (Serre
duality) and $`h^1(\mathrm{End}\,F) \ge h^1(\mathcal{O}_X) = 2`$, since the trace splits
$`\mathcal{O}_X \to \mathrm{End}\,F \to \mathcal{O}_X`$. Hence $`\lambda = (h^1(\mathrm{End}\,F) - 2)/2 \ge 0`$.

> **Proved from** [Riemann–Roch for $`\mathrm{End}\,F`$](Results#chiend).
>
> CA: `OpenBogomolovSemistable`: `HUqL5fQXrazqWaDEbMgaW1nMCJq7bDEqaVDXSUAuFJv4` (proved); `bogomolovSemistable_of_chiEndFormula`: `9aBnqhakhPvqNLecmg5LkUHECzSKM3tjtqf3R95SEYC8` (proved)

<details><summary>Lean: <code>AbelianPetri.BogomolovSemistable</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/NoLineBundle.lean#L96">NoLineBundle.lean:96</a>)</summary>

```lean
def BogomolovSemistable : Prop :=
  ∀ F : X.left.Modules, IsMuSemistable X L F → 0 ≤ lam X L F
```

</details>
<details><summary>Lean: <code>AbelianPetri.bogomolovSemistable_of_chiEndFormula</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/BogomolovProof.lean#L1093">BogomolovProof.lean:1093</a>)</summary>

```lean
theorem bogomolovSemistable_of_chiEndFormula (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] [IsIntegral X.left] (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) (hχ : 0 < chi X L)
    (hC : Bogo.ChiEndFormula X L) : BogomolovSemistable X L
```

</details>
<details><summary>Lean: <code>AbelianPetri.endCohomology</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/BogomolovProof.lean#L1077">BogomolovProof.lean:1077</a>)</summary>

```lean
theorem endCohomology (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) : EndCohomology' X L
```

</details>

## Chapter 3: one homomorphism to the curve

<a id="image"></a>

### Theorem (The image on the curve (Prop. 3.1))

For a nonzero $`\varphi : E \to i_*B`$, $`B = \mathcal{O}_C(K - D)`$, the image of $`\varphi`$ is
$`i_*B(-P)`$ for an effective $`P`$, and $`\varphi`$ is onto when $`\deg P = 0`$.

The coimage of $`\varphi`$ is coherent and killed by the ideal of $`C`$, so it is $`i_*G`$ with
$`G \subseteq B`$ ($`i_*`$ is fully faithful). A nonzero coherent subsheaf of a line bundle on a smooth
curve is invertible: its stalks are nonzero submodules of free rank-one modules over discrete
valuation rings or the function field. Comparing meromorphic sections, its class is that of
$`K - D - P`$ with $`P \ge 0`$. If $`\deg P = 0`$ then $`P = 0`$, and a mono between isomorphic line
bundles on a proper integral curve is an isomorphism.

> **Proved.**
>
> CA: `OpenImageOnCurve`: `BvEyNF3GVdTVrLfanXaFdZVV2ZUY5zRAiDj3KkgurHZE` (proved); `imageOnCurve`: `Djaj7EsQU7G9pXZXFA1ApWoFySthDnHYbLQtDKEHhEpD` (proved)

<details><summary>Lean: <code>AbelianPetri.ImageOnCurve</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/LMBundleMaps.lean#L88">LMBundleMaps.lean:88</a>)</summary>

```lean
def ImageOnCurve : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsBasePointFree (curveOf X L t) D → IsLMData L t D s →
    ∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), φ ≠ 0 →
    ∃ P, 0 ≤ P ∧ ∃ φ' : lmE _ s ⟶ pushedLineBundle L t (K - D - P), Epi φ' ∧
      (divDeg P = 0 → Epi φ)
```

</details>
<details><summary>Lean: <code>AbelianPetri.imageOnCurve</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/ImageOnCurveProof.lean#L368">ImageOnCurveProof.lean:368</a>)</summary>

```lean
theorem imageOnCurve [IsLocallyNoetherian X.left] : ImageOnCurve X L
```

</details>

<a id="count"></a>

### Theorem (Counting homomorphisms (§3))

If every nonzero $`\varphi : E \to i_*B`$ factors through $`\mathrm{can}`$ and every nonzero
endomorphism of $`E`$ is invertible, then $`h^0(C, B \otimes i^*E^\vee) = 1`$.

$`E`$ and $`E^\vee`$ are vector bundles and $`E^\vee`$ is the dual of $`E`$, so
$`H^0(C, B \otimes i^*E^\vee) \cong \mathrm{Hom}_C(i^*E, B) \cong \mathrm{Hom}_X(E, i_*B)`$.
Composition with $`\mathrm{can}`$ identifies $`\mathrm{End}(E)`$ with $`\mathrm{Hom}(E, i_*B)`$, and a
finite-dimensional $`\mathbb{C}`$-algebra whose nonzero elements are units is $`\mathbb{C}`$.

> **Proved.**
>
> CA: `OpenHomCount`: `54E5yoXkQX7b2kBbJHHkHHvMaASfSAXH3tLt1K1gJZ9Y` (proved); `homCount`: `G8YhWpL5mPPYQTqxjypDnwMHEQXoLG9qiXSBvABVUXSU` (proved); `h0TwistLinearEquiv`: `HzfrwGYzeNJPyMe9UDUQwKvhgUw54mYGuoghAym5m7Fy` (definition); `finrank_hom_eq_one`: `Hxitejr8u3AubVdx6JaXuPsL3Aq5ggwN5FnfwiejN8bc` (proved)

<details><summary>Lean: <code>AbelianPetri.HomCount</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/HomFromKernels.lean#L118">HomFromKernels.lean:118</a>)</summary>

```lean
def HomCount : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsLMData L t D s →
    ∀ can : lmE _ s ⟶ pushedLineBundle L t (K - D), can ≠ 0 →
    (∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), φ ≠ 0 → ∃ e, φ = e ≫ can) →
    (∀ e : lmE _ s ⟶ lmE _ s, e ≠ 0 → IsIso e) →
    homTwist L t D K s = 1
```

</details>
<details><summary>Lean: <code>AbelianPetri.homCount</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/HomCountProof.lean#L342">HomCountProof.lean:342</a>)</summary>

```lean
theorem homCount (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hdim : topologicalKrullDim X.left = 2) : HomCount X L
```

</details>
<details><summary>Lean: <code>AbelianPetri.h0TwistLinearEquiv</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/HomCountProof.lean#L165">HomCountProof.lean:165</a>)</summary>

```lean
noncomputable def h0TwistLinearEquiv (E : Y.Modules)
    (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E) (B : C.Modules) :
    letI := Scheme.Modules.linearOverBase p
    cohomologyOverField k (i ≫ p)
        ((Stacks.Duality.LocallyFreeTwist.twist C (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf
          ((Scheme.Modules.pullback i).obj E))).obj B) 0 ≃ₗ[k]
      (E ⟶ (Scheme.Modules.pushforward i).obj B) :=
  by
    letI := Scheme.Modules.linearOverBase (i ≫ p)
    letI : Linear k (Stacks.Duality.LocallyFreeTwist.Mod C) := Scheme.Modules.linearOverBase (i ≫ p)
    letI := Scheme.Modules.linearOverBase p
    haveI hG : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
        (show Stacks.Duality.LocallyFreeTwist.Mod C from (Scheme.Modules.pullback i).obj E) :=
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme i E hE
    let adj := @Stacks.Duality.LocallyFreeTwist.twistAdjunction C
      ((Scheme.Modules.pullback i).obj E) hG
    haveI hadd : (Stacks.Duality.LocallyFreeTwist.twist C
        (Stacks.Duality.LocallyFreeTwist.dual ((Scheme.Modules.pullback i).obj E))).Additive :=
      have := adj.isRightAdjoint
      Functor.additive_of_preserves_binary_products _
    letI hlin : (Stacks.Duality.LocallyFreeTwist.twist C
        (Stacks.Duality.LocallyFreeTwist.dual ((Scheme.Modules.pullback i).obj E))).Linear k :=
      Stacks.Duality.LocallyFreeTwist.twist_linear (i ≫ p) _
    letI : (Scheme.Modules.pushforward i).Linear k := pushforward_linear_overBase i p
    let G := (Scheme.Modules.pullback i).obj E
    let T : C.Modules := (Stacks.Duality.LocallyFreeTwist.twist C
        (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf G)).obj B
    let TG : C.Modules := (Stacks.Duality.LocallyFreeTwist.twist C G).obj (Stacks.Ample.unitModule C)
    let e1 : cohomologyOverField k (i ≫ p) T 0 ≃ₗ[k] (Stacks.Ample.unitModule C ⟶ T) :=
      (unitHomLinearEquivCohomologyOverFieldZero (i ≫ p) T).symm
    let e2 : (Stacks.Ample.unitModule C ⟶ T) ≃ₗ[k]
        (TG ⟶ B) :=
      (@adjHomLinearEquiv k _ C.Modules C.Modules _ _ _ _ (Scheme.Modules.linearOverBase (i ≫ p))
        (Scheme.Modules.linearOverBase (i ≫ p)) _ _ adj hadd hlin (Stacks.Ample.unitModule C) B).symm
    let e3 : (TG ⟶ B) ≃ₗ[k] (G ⟶ B) :=
      Linear.homCongr k (twistUnitIso' G : TG ≅ G) (Iso.refl B)
    let e4 : (G ⟶ B) ≃ₗ[k] (E ⟶ (Scheme.Modules.pushforward i).obj B) :=
      adjHomLinearEquiv (Scheme.Modules.pullbackPushforwardAdjunction i) E B
    exact e1.trans (e2.trans (e3.trans e4))
```

</details>
<details><summary>Lean: <code>AbelianPetri.finrank_hom_eq_one</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/HomCountProof.lean#L103">HomCountProof.lean:103</a>)</summary>

```lean
theorem finrank_hom_eq_one {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] {E P : C}
    (can : E ⟶ P) (hcan : can ≠ 0) (hfac : ∀ φ : E ⟶ P, φ ≠ 0 → ∃ e, φ = e ≫ can)
    (hsimple : ∀ e : E ⟶ E, e ≠ 0 → IsIso e) [FiniteDimensional ℂ (E ⟶ P)] :
    Module.finrank ℂ (E ⟶ P) = 1
```

</details>

<a id="cs"></a>

### Theorem (The canonical sequence)

Given the [cokernel on the curve](Named-statements#cs), the canonical map is onto with kernel
$`H^0(A)^\vee \otimes \mathcal{O}_X`$.

The dual $`\iota`$ of $`E^\vee \subset H^0(A) \otimes \mathcal{O}_X`$ is injective: multiplication by
$`t`$ kills $`i_*A`$, so every stalk of $`\mathcal{O}_X^h`$ has a nonzero multiple in $`E^\vee`$. The
same stalkwise lift shows that $`t`$ kills the cokernel, so the cokernel is $`i_*N`$ for a sheaf $`N`$
on $`C`$. Stalkwise the cokernel is $`\mathcal{O}_X/(f)`$ ($`\mathrm{Ext}^1(R/(f), R) \cong R/(f)`$), so
$`N`$ is a line bundle. Its
cokernel has $`\chi = n - \deg A = \chi(A^\vee \otimes K_C)`$, and a line bundle $`N`$ with
$`N \otimes A \cong L|_C`$ is $`A^\vee \otimes K_C`$ because $`L|_C \cong K_C`$ (the canonical class is
that of $`L|_C`$, [above](#can)).

> **Proved.**
>
> CA: `OpenCanonicalSequence`: `DJkUAx7bExbP8jx5TAUKgKuGA27bDaFganvQVznUW2Sn` (open)

<details><summary>Lean: <code>AbelianPetri.CanonicalSequence</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/Prop315Proof.lean#L304">Prop315Proof.lean:304</a>)</summary>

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
<details><summary>Lean: <code>AbelianPetri.canonicalSequence_of_cokernelOnCurve</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/CanonicalSequenceProof.lean#L332">CanonicalSequenceProof.lean:332</a>)</summary>

```lean
theorem canonicalSequence_of_cokernelOnCurve (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hq : CokernelOnCurve X L) : P315.CanonicalSequence X L
```

</details>
<details><summary>Lean: <code>AbelianPetri.mono_lmIota</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/CanonicalSequenceProof.lean#L228">CanonicalSequenceProof.lean:228</a>)</summary>

```lean
theorem mono_lmIota {X : Over (Spec (.of ℂ))} [IsIntegral X.left] [IsLocallyNoetherian X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (t : Γ(L, ⊤)) (ht : t ≠ 0)
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ) {h : ℕ} (s : Fin h → (pushedLineBundle L t D).sections) :
    Mono (lmIota _ s)
```

</details>
<details><summary>Lean: <code>AbelianPetri.cokernel_lmIota_mem_essImage</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/CokernelImage.lean#L247">CokernelImage.lean:247</a>)</summary>

```lean
theorem cokernel_lmIota_mem_essImage {X : Over (Spec (.of ℂ))} [IsIntegral X.left]
    [IsLocallyNoetherian X.left] (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (t : Γ(L, ⊤)) (ht : t ≠ 0)
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ) {h : ℕ} (s : Fin h → (pushedLineBundle L t D).sections) :
    (Scheme.Modules.pushforward (curveι L t)).essImage (cokernel (lmIota _ s))
```

</details>
<details><summary>Lean: <code>AbelianPetri.isInvertible_of_pushforward_iso_cokernel</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/CokernelInvertible.lean#L312">CokernelInvertible.lean:312</a>)</summary>

```lean
theorem isInvertible_of_pushforward_iso_cokernel {X : Over (Spec (.of ℂ))} [IsIntegral X.left]
    [IsLocallyNoetherian X.left] (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (t : Γ(L, ⊤)) (ht : t ≠ 0)
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    {h : ℕ} (s : Fin h → (pushedLineBundle L t D).sections) (hepi : Epi (evalMap _ s))
    (N : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
    (eN : (Scheme.Modules.pushforward (curveι L t)).obj N ≅ cokernel (lmIota _ s)) :
    Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property N
```

</details>
<details><summary>Lean: <code>AbelianPetri.cokernelClassInv_of_pairing</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/CokernelPairing.lean#L90">CokernelPairing.lean:90</a>)</summary>

```lean
theorem cokernelClassInv_of_pairing (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (H : CokernelPairing X L) : CokernelClassInv X L
```

</details>
<details><summary>Lean: <code>AbelianPetri.cokernelClassInv_of_twistMap</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/CokernelTwist.lean#L76">CokernelTwist.lean:76</a>)</summary>

```lean
theorem cokernelClassInv_of_twistMap (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (H : TwistMap X L) : CokernelClassInv X L
```

</details>
<details><summary>Lean: <code>AbelianPetri.twistFamily_of_stalkTwistRelation</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/TwistFamilyProof.lean#L331">TwistFamilyProof.lean:331</a>)</summary>

```lean
theorem twistFamily_of_stalkTwistRelation (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (H : StalkTwistRelation) : TwistFamily X L
```

</details>
<details><summary>Lean: <code>AbelianPetri.stalkTwistRelation</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/StalkTwist.lean#L228">StalkTwist.lean:228</a>)</summary>

```lean
theorem stalkTwistRelation : StalkTwistRelation
```

</details>
<details><summary>Lean: <code>AbelianPetri.twistFamily</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/BNStrata.lean#L1213">BNStrata.lean:1213</a>)</summary>

```lean
noncomputable def twistFamily [Stacks.Ample.IsInvertibleModule X.left L] (b : Fin n → Γ(L, ⊤))
    {W : Scheme.{0}} (p : W ⟶ affSp n) (𝒜 : (pullback (univQ b) p).Modules)
    (hA : Stacks.Ample.IsInvertibleModule _ 𝒜) : (pullback (univQ b) p).Modules :=
  (Stacks.Picard.picardRepresentative _
    (cls 𝒜 - Stacks.Picard.schemePullbackClass (famToX b p) (cls L))).obj
```

</details>

<a id="ext"></a>

### Theorem (Prop. 3.15: stable extensions)

A non-split extension $`0 \to \mathcal{O}_X^m \to F \to E_{C,A} \to 0`$ is
$`F \cong \mathcal{O}_X^k \oplus F''`$ with $`k < m`$ and $`F''`$ $`\mu_H`$-stable.

The thesis cites Prop. 2.3, whose induction needs distinct summands
([notes](Notes-on-the-thesis#stable-extensions)). Instead: split off one $`\mathcal{O}_X`$ at a time
(a nonzero endomorphism of $`\mathcal{O}_X`$ is invertible) until the extension is minimal, i.e. no
quotient $`\mathcal{O}^m \to \mathcal{O}^j`$ extends to $`F`$. For a minimal one and a saturated
$`G \subseteq F`$, the slopes leave only the case where $`G \cap \mathcal{O}^m`$ has degree $`0`$ and $`G`$
maps onto $`E`$ up to rank; then $`G \cap \mathcal{O}^m`$ lies in a trivial summand
$`\mathcal{O}^k \subseteq \mathcal{O}^m`$, the complement maps isomorphically onto $`F/G`$ (Hartogs), and
$`F \to F/G`$ extends a quotient of $`\mathcal{O}^m`$, against minimality.

> **Proved.**
>
> CA: `OpenExtensionStable`: `2h8neUPkzUiumtdANS5iRdDMmViKM7QA6UXfMM92WXVJ` (proved); `extensionStable`: `3ozscbrSLYQ1qkwyzmGLXCw1Lg6PbGUzZwnTWc59M2QU` (proved)

<details><summary>Lean: <code>AbelianPetri.ExtensionStable</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/HomFromKernels.lean#L83">HomFromKernels.lean:83</a>)</summary>

```lean
def ExtensionStable : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsBasePointFree (curveOf X L t) D → IsLMData L t D s → 0 < chi X (lmE _ s) →
    ∀ (m : ℕ) (F : X.left.Modules) (f : trivialSheaf X.left m ⟶ F) (g : F ⟶ lmE _ s)
      (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact →
      IsEmpty (ShortComplex.mk f g w).Splitting →
      ∃ k < m, ∃ F'' : X.left.Modules,
        Nonempty (F ≅ trivialSheaf X.left k ⊞ F'') ∧ IsMuStable X L F''
```

</details>
<details><summary>Lean: <code>AbelianPetri.extensionStable</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/ExtensionStableProof.lean#L316">ExtensionStableProof.lean:316</a>)</summary>

```lean
theorem extensionStable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (n : ℕ) (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) :
    ExtensionStable X L
```

</details>

<a id="p315"></a>

### Theorem (Prop. 3.15: every map is a multiple of the canonical one)

Given the [canonical sequence](#cs) and [Bogomolov's
inequality](#bog), every $`\varphi \colon E_{C,A} \to i_*(A^\vee \otimes K_C)`$ is a
multiple of the canonical map, so $`\hom(E_{C,A}, i_*(A^\vee \otimes K_C)) = 1`$.

Let $`T`$ be $`\mu_H`$-stable with $`c_1(T) \cdot H = H^2`$ and $`\chi(T) > 0`$, $`a \colon T \to S`$ onto with
kernel $`\mathcal{O}_X^m`$, and $`b \colon T \to S`$. Pulling $`a`$ back along $`b`$ gives an extension of
$`T`$ by $`\mathcal{O}_X^m`$. If it splits, $`b = e \circ a`$ for an endomorphism $`e`$ of $`T`$, a scalar
since $`T`$ is simple. If not, it contains a minimal extension $`T'`$ of $`T`$ by
$`\mathcal{O}_X^{m'}`$, $`m' \ge 1`$, which is stable ([above](#ext)) with
$`\lambda(T') = \lambda(T) - m'\chi(T)`$; apply the same to the two maps $`T' \to T`$. Bogomolov's
$`\lambda \ge 0`$ ends the descent. The thesis's route through Mukai's homogeneous kernels and
Prop. 3.14 is not needed. With simple closed base points the universal member is still regular there (some
$`s_i \notin \mathfrak{m}^2`$), and the same argument goes through.

> **Proved from** [Degrees are divisible](Results#div), [Bogomolov's inequality](Results#bog), [The canonical sequence](Results#cs), [One homomorphism to the curve](The-argument#homone).
>
> CA: `OpenProp315`: `82rLAicrKKYC1mQ9TKAZvS4myGAKfkh9BYPZww6q5bnj` (open)

<details><summary>Lean: <code>AbelianPetri.Prop315</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/HomFromKernels.lean#L97">HomFromKernels.lean:97</a>)</summary>

```lean
def Prop315 : Prop :=
  ExtensionStable X L →
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s → 0 < chi X (lmE _ s) →
    ∀ can : lmE _ s ⟶ pushedLineBundle L t (K - D), Epi can →
    ∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), φ ≠ 0 →
      IsHomogeneous X (kernel φ) → IsUnipotent (kernel φ) →
      ∃ e : lmE _ s ⟶ lmE _ s, e ≠ 0 ∧ φ = e ≫ can
```

</details>
<details><summary>Lean: <code>AbelianPetri.prop315_of_canonicalSequence</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/Prop315Proof.lean#L361">Prop315Proof.lean:361</a>)</summary>

```lean
theorem prop315_of_canonicalSequence (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hpos : 0 < chi X L) (hdiv : DegreeDivisible X L)
    (hBog : BogomolovSemistable X L) (hcs : CanonicalSequence X L) : Prop315 X L
```

</details>
<details><summary>Lean: <code>AbelianPetri.homIsOne_of_canonicalSequence</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/Prop315Proof.lean#L384">Prop315Proof.lean:384</a>)</summary>

```lean
theorem homIsOne_of_canonicalSequence (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hBog : BogomolovSemistable X L) (hcs : CanonicalSequence X L) : HomIsOne X L n
```

</details>

## The linear system

<a id="bert"></a>

### Theorem (Bertini in characteristic 0 and the base locus)

If $`|L|`$ has no base points, the generic $`C \in |L|`$ is a smooth curve of genus $`n + 1`$.

The universal member $`\sum x_i s_i = 0`$ over the parameter space is smooth over $`X`$ where the
$`s_i`$ generate, hence regular; its generic fibre over the parameters is regular, so smooth in
characteristic 0, and smoothness spreads out to a nonempty open set. No embedding by $`|L|`$ is
needed.

The base locus of $`|L|`$: its points are closed (every member has one curve component), two members
without common component meet in a scheme of length $`L \cdot L = 2n`$ (the Koszul identity), lengths
are at least 1 and length one means a simple base point. With simple base points the universal
member is still regular there, and the same argument gives a smooth generic member.

> **Proved.**
>
> CA: `baseLocus_of`: `swcR8F2QTQy5gzgVnE85uB4ZZCehBdSHHcoU5cMsyJ7` (proved)

<details><summary>Lean: <code>AbelianPetri.forGeneral_smooth_of_charZero</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/CharZeroBertini.lean#L817">CharZeroBertini.lean:817</a>)</summary>

```lean
theorem forGeneral_smooth_of_charZero [Smooth D.toBase] [CharZero D.k] [CompactSpace D.X]
    (hgen : D.Generates) :
    D.ForGeneral (fun K _ _ w =>
      ∀ a : Fin (Module.finrank D.k D.V) → K,
        w = ∑ i, TensorProduct.tmul D.k (D.basis i) (a i) →
          Smooth ((D.specializedDivisor K a).subschemeι ≫ D.baseChangeToSpec K))
```

</details>
<details><summary>Lean: <code>AbelianPetri.genericSmoothCurve_of_generates</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/CharZeroBertini.lean#L848">CharZeroBertini.lean:848</a>)</summary>

```lean
theorem genericSmoothCurve_of_generates [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
    {n : ℕ} (hn : 1 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hgen : have
```

</details>
<details><summary>Lean: <code>AbelianPetri.forGeneral_smooth_of_simpleBasePoints</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/SimpleBasePoints.lean#L576">SimpleBasePoints.lean:576</a>)</summary>

```lean
theorem forGeneral_smooth_of_simpleBasePoints [Smooth D.toBase] [CharZero D.k] [IsAlgClosed D.k]
    [CompactSpace D.X] (h : ChartSimpleBasePoints D) :
    D.ForGeneral (fun K _ _ w =>
      ∀ a : Fin (Module.finrank D.k D.V) → K,
        w = ∑ i, TensorProduct.tmul D.k (D.basis i) (a i) →
          Smooth ((D.specializedDivisor K a).subschemeι ≫ D.baseChangeToSpec K))
```

</details>
<details><summary>Lean: <code>AbelianPetri.baseLocus_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/BaseLocusCount.lean#L213">BaseLocusCount.lean:213</a>)</summary>

```lean
theorem baseLocus_of [IsIntegral X.left] (n : ℕ) (hcl : BasePointsClosed X L)
    (hlen : BaseLengthBound X L n) (hK : KLTranslations X L n) : BaseLocus X L n
```

</details>
<details><summary>Lean: <code>AbelianPetri.basePointsClosed_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/BasePointsClosed.lean#L345">BasePointsClosed.lean:345</a>)</summary>

```lean
theorem basePointsClosed_of (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (n : ℕ) (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) :
    BasePointsClosed X L
```

</details>
<details><summary>Lean: <code>AbelianPetri.twoMembers_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/LengthBound.lean#L113">LengthBound.lean:113</a>)</summary>

```lean
theorem twoMembers_of (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) : TwoMembers L
```

</details>
<details><summary>Lean: <code>AbelianPetri.lengthOneSimple_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/LengthBound.lean#L202">LengthBound.lean:202</a>)</summary>

```lean
theorem lengthOneSimple_of (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
    (h : LocalLengthOne L) : LengthOneSimple L
```

</details>
<details><summary>Lean: <code>AbelianPetri.zeroDimLength_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/ZeroDim.lean#L85">ZeroDim.lean:85</a>)</summary>

```lean
theorem zeroDimLength_of : ZeroDimLength X
```

</details>
<details><summary>Lean: <code>AbelianPetri.localLengthOne_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/LocalLength.lean#L59">LocalLength.lean:59</a>)</summary>

```lean
theorem localLengthOne_of {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] : LocalLengthOne L
```

</details>
<details><summary>Lean: <code>AbelianPetri.curveCut_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/CurveCut.lean#L203">CurveCut.lean:203</a>)</summary>

```lean
theorem curveCut_of (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hd : topologicalKrullDim X.left ≤ ((2 : ℕ) : WithBot ℕ∞)) : Koszul.CurveCut L hd
```

</details>

<a id="kl"></a>

### Theorem (The group $`K(L)`$)

$`K(L) = \{a : t_a^*L \cong L\}`$ is the kernel of the additive map
$`\varphi_L(a) = [t_a^*L] - [L]`$ (theorem of the square). It is closed, finite, reduced, of order at
least $`\chi(L)^2`$, and its translations preserve the base locus of $`|L|`$ and act freely on it.

Mumford's argument on $`X \times X`$ with $`M = \mu^*L \otimes \mathrm{pr}_2^*L^\vee`$: the shear carries
$`\mathrm{pr}_1^*L \otimes \mathrm{pr}_2^*L^\vee`$ to $`M`$, Künneth gives $`\chi(M) = \chi(L)\chi(L^\vee)`$,
a nontrivial class of $`\mathrm{Pic}^0`$ has no cohomology, so $`R^i\mathrm{pr}_{1*}M = 0`$ for $`i \ne 2`$
and $`R^2`$ is supported on $`K(L)`$ (cohomology and base change along $`\mathrm{pr}_1`$). Finiteness:
the seesaw on $`Y \times Y`$ (local half) and no curve in $`K(L)`$, since such a curve would have
$`C^2 = 0`$ against $`\mathrm{NS}(X) = \mathbb{Z}L`$. Reducedness: $`T_0K(L) = 0`$ (Cartier, through a
finite group scheme at the origin); a non-reduced stalk of $`R^2`$ would give a non-constant
$`\mathbb{C}[\varepsilon]`$-point along which the Mumford bundle is trivial (a line bundle on
$`X[\varepsilon]`$ with $`R^2`$ of length 2 is trivial, by top-degree Serre duality).

> **Proved.**
>
> CA: `openKLCurveIsotropic`: `AhrpFWt3qneF7BBN9n8MQA5ndNYTACYBCPoZfFZwLG8i` (proved); `openKLClosed`: `Kego2HaYS33b76j6Z5MNbfWQV1T17BnLKKbXoiZ3db2` (proved); `seesawOpen`: `53J28sDoRjJGQc4FhUtoB4FK1ycKLt6Ns1ySmomLD6E` (proved); `openKLFinite`: `9UriLNHJTWwX8Na4pjY4qBRZvhVi234uYogSsv6G9qwA` (proved); `openTangentKernelZeroPic`: `49at9FkL4hrStWKP5J9kKfmc8UssNa8BnF6LF6nY2Aj5` (proved); `openKLStalkReduced_of_dualPoint`: `FxJz5RgGAgibKZbCF7EBb1bjvYW1iHvPzZMozM58DKRN` (proved); `openDualPointOfNonReduced`: `FFGxj5SM91x1fyHyqsYnjvj9Q2HzzWPDFEoBK6tMQb7y` (proved); `openKLStalkReduced`: `B4bd6neTnxatCtNpgAo8WcbtW37NN9KXT2xsnhXDYQ1J` (proved)

<details><summary>Lean: <code>AbelianPetri.phi_mul</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/KLPhi.lean#L67">KLPhi.lean:67</a>)</summary>

```lean
theorem phi_mul (a b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    phi X L (a * b) = phi X L a + phi X L b
```

</details>
<details><summary>Lean: <code>AbelianPetri.shearChi</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/KLRiemannRoch.lean#L164">KLRiemannRoch.lean:164</a>)</summary>

```lean
theorem shearChi : ShearChi X L
```

</details>
<details><summary>Lean: <code>AbelianPetri.chiProduct_holds</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/KLLeray.lean#L616">KLLeray.lean:616</a>)</summary>

```lean
theorem chiProduct_holds (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) : ChiProduct X L
```

</details>
<details><summary>Lean: <code>AbelianPetri.lerayEdgeLinear</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/KLEdge.lean#L87">KLEdge.lean:87</a>)</summary>

```lean
theorem lerayEdgeLinear : LerayEdgeLinear
```

</details>
<details><summary>Lean: <code>AbelianPetri.mumfordVanish_of_global</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/KLMumford.lean#L74">KLMumford.lean:74</a>)</summary>

```lean
theorem mumfordVanish_of_global (hg : GlobalVanishM X L) (hs : RqSuppFinite X L) :
    MumfordVanish X L
```

</details>
<details><summary>Lean: <code>AbelianPetri.hi_eq_zero</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/KLVanish.lean#L194">KLVanish.lean:194</a>)</summary>

```lean
theorem hi_eq_zero (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0) (i : ℕ) : hi X P i = 0
```

</details>
<details><summary>Lean: <code>AbelianPetri.globalVanishM</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/KLVanish.lean#L506">KLVanish.lean:506</a>)</summary>

```lean
theorem globalVanishM (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) : GlobalVanishM X L
```

</details>
<details><summary>Lean: <code>AbelianPetri.mumfordBaseChange</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/KLBaseChange.lean#L99">KLBaseChange.lean:99</a>)</summary>

```lean
theorem mumfordBaseChange : MumfordBaseChange X L
```

</details>
<details><summary>Lean: <code>AbelianPetri.mumfordTopBaseChange</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/MumfordStalks.lean#L692">MumfordStalks.lean:692</a>)</summary>

```lean
theorem mumfordTopBaseChange : MumfordTopBaseChange X L
```

</details>
<details><summary>Lean: <code>AbelianPetri.openKLCurveIsotropic</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/OpenPoints.lean#L1041">OpenPoints.lean:1041</a>)</summary>

```lean
theorem openKLCurveIsotropic : OpenKLCurveIsotropic
```

</details>
<details><summary>Lean: <code>AbelianPetri.openKLClosed</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/OpenPoints.lean#L1045">OpenPoints.lean:1045</a>)</summary>

```lean
theorem openKLClosed : OpenKLClosed
```

</details>
<details><summary>Lean: <code>AbelianPetri.seesawOpen</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/KLSeesaw.lean#L388">KLSeesaw.lean:388</a>)</summary>

```lean
theorem seesawOpen : SeesawOpen
```

</details>
<details><summary>Lean: <code>AbelianPetri.openKLFinite</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/OpenPoints.lean#L1113">OpenPoints.lean:1113</a>)</summary>

```lean
theorem openKLFinite : OpenKLFinite
```

</details>
<details><summary>Lean: <code>AbelianPetri.openTangentKernelZeroPic</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/KLOrigin.lean#L1684">KLOrigin.lean:1684</a>)</summary>

```lean
theorem openTangentKernelZeroPic :
    OnEverySetting fun _ _ _ L _ _ => InfBN.TangentKernelZeroPic L
```

</details>
<details><summary>Lean: <code>AbelianPetri.dualTopTrivial</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/KLDualTop.lean#L586">KLDualTop.lean:586</a>)</summary>

```lean
theorem dualTopTrivial (hdim : topologicalKrullDim X.left = 2) : DualTopTrivial X
```

</details>
<details><summary>Lean: <code>AbelianPetri.openKLStalkReduced_of_dualPoint</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/KLReduced.lean#L478">KLReduced.lean:478</a>)</summary>

```lean
theorem openKLStalkReduced_of_dualPoint (h1 : OpenDualPointOfNonReduced) : OpenKLStalkReduced
```

</details>
<details><summary>Lean: <code>AbelianPetri.openDualPointOfNonReduced</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/KLFirstOrder.lean#L543">KLFirstOrder.lean:543</a>)</summary>

```lean
theorem openDualPointOfNonReduced : OpenDualPointOfNonReduced
```

</details>
<details><summary>Lean: <code>AbelianPetri.openKLStalkReduced</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/KLFirstOrder.lean#L555">KLFirstOrder.lean:555</a>)</summary>

```lean
theorem openKLStalkReduced : OpenKLStalkReduced
```

</details>
<details><summary>Lean: <code>AbelianPetri.klTranslations_of</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/KLGroup.lean#L107">KLGroup.lean:107</a>)</summary>

```lean
theorem klTranslations_of [LocallyOfFiniteType X.hom] (n : ℕ)
    (hcl : BasePointsClosed X L)
    (f : Fin (n ^ 2) → (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) (hf : Function.Injective f)
    (hK : ∀ i, Nonempty ((Scheme.Modules.pullback (translate X (f i)).left).obj L ≅ L)) :
    KLTranslations X L n
```

</details>

## Chapter 1

<a id="l110"></a>

### Theorem (Lemma 1.10 and the infinitesimal criterion)

$`\dim \ker \delta(C, A) + 1 = \hom(E_{C,A}, i_*(A^\vee \otimes K_C))`$, so $`\delta(C, A)`$ is injective
exactly when the hom is one-dimensional. With the statements of [chapter 1](Named-statements), Petri holds on the generic curve when the hom is $`1`$ on every curve.

The construction of p. 11 is a short exact sequence on $`C`$ whose long exact sequence starts
$`0 \to H^0(\mathcal{O}_C) \to \mathrm{Hom}(E|_C, A^\vee \otimes K_C) \to \ker \mu_0 \xrightarrow{\delta} H^1(\mathcal{O}_C)`$. If Petri failed on a dense set, the Sard step gives a
failing $`(C, A)`$ along every deformation of which $`A`$ extends, while a $`w \ne 0`$ in $`\ker \mu_0`$
has $`\delta w \ne 0`$, and Prop. 1.8 gives a deformation along which $`A`$ does not extend; the pairing with
$`H^1(\mathcal{O}_C)`$ is Serre duality on $`C`$, through $`N_C \cong K_C`$ (adjunction, $`K_X`$
trivial: proved).

> **Proved.**
>
> CA: `Costruzione.finrank_ker_delta_add`: `EUBWFRXL34fdfWN3CznSnHbU7y6x41B7F1iMryaDU77X` (proved); `infinitesimalCriterion_of_corollary19`: `2y1svKLGGfcTvSBJG7iVgoM7qTAe6Jh4foCZmHxSzvZB` (proved); `Sard.h0BaseChangeComplex`: `97vuBTuhpmgSeUoCJFZNL2gu1XFxLggHNJq11uZZp5ob` (proved)

<details><summary>Lean: <code>AbelianPetri.Costruzione.finrank_ker_delta_add</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/Lemma110.lean#L206">Lemma110.lean:206</a>)</summary>

```lean
theorem Costruzione.finrank_ker_delta_add
    {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    {s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections}
    (c : Costruzione L t D K s)
    [FiniteDimensional ℂ (cohomologyOverField ℂ (curveOf X L t) (twistSheaf L t D K s) 0)]
    (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
      cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1)
    (hd : Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d) :
    Module.finrank ℂ (LinearMap.ker (c.delta d)) +
      Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (structureModule _) 0) =
      homTwist L t D K s
```

</details>
<details><summary>Lean: <code>AbelianPetri.infinitesimalCriterion_of_corollary19</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/Lemma110.lean#L310">Lemma110.lean:310</a>)</summary>

```lean
theorem infinitesimalCriterion_of_corollary19 {X : Over (Spec (.of ℂ))} {L : X.left.Modules}
    {n : ℕ} (h : Corollary19 X L n) : InfinitesimalCriterion X L n
```

</details>
<details><summary>Lean: <code>AbelianPetri.corollary19_of_round2</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/SardStrata.lean#L381">SardStrata.lean:381</a>)</summary>

```lean
theorem corollary19_of_round2 [IsIntegral X.left] [IsProper X.hom]
    (hsm : SmoothGenerically X L n) (hdeg : DegreeBound) (hP : ExistsBNPieces X L n)
    (hL : LineBundleH0 X L) (hT : TrivialH0) (hp : Pareschi18NormalSpan X L n) :
    Corollary19 X L n
```

</details>
<details><summary>Lean: <code>AbelianPetri.epsSequence</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/SardFamily.lean#L510">SardFamily.lean:510</a>)</summary>

```lean
theorem epsSequence : EpsSequence
```

</details>
<details><summary>Lean: <code>AbelianPetri.universalCurveBaseChange</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/SardFamily.lean#L195">SardFamily.lean:195</a>)</summary>

```lean
theorem universalCurveBaseChange [Stacks.Ample.IsInvertibleModule X.left L] :
    UniversalCurveBaseChange X L n
```

</details>
<details><summary>Lean: <code>AbelianPetri.kernelDimDualNumbers</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/SardGrauert.lean#L535">SardGrauert.lean:535</a>)</summary>

```lean
theorem kernelDimDualNumbers : KernelDimDualNumbers
```

</details>
<details><summary>Lean: <code>AbelianPetri.Sard.h0BaseChangeComplex</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/SardH0Proof.lean#L94">SardH0Proof.lean:94</a>)</summary>

```lean
theorem Sard.h0BaseChangeComplex : Sard.H0BaseChangeComplex
```

</details>
<details><summary>Lean: <code>AbelianPetri.sameZeroSchemeUnit</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/SardUniversal.lean#L96">SardUniversal.lean:96</a>)</summary>

```lean
theorem sameZeroSchemeUnit : SameZeroSchemeUnit
```

</details>
<details><summary>Lean: <code>AbelianPetri.zeroSchemeClosedFibre</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/SardUniversal.lean#L141">SardUniversal.lean:141</a>)</summary>

```lean
theorem zeroSchemeClosedFibre : ZeroSchemeClosedFibre
```

</details>
<details><summary>Lean: <code>AbelianPetri.trivialH0</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/SardBaseChange.lean#L92">SardBaseChange.lean:92</a>)</summary>

```lean
theorem trivialH0 : TrivialH0
```

</details>
<details><summary>Lean: <code>AbelianPetri.sectionsDualBaseChange</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/SardBaseChange.lean#L36">SardBaseChange.lean:36</a>)</summary>

```lean
theorem sectionsDualBaseChange {C : Scheme.{0}} (fC : C ⟶ Spec (.of ℂ)) [CompactSpace C]
    [QuasiSeparatedSpace C] (F : C.Modules) [F.IsQuasicoherent] {Z : Scheme.{0}} {p : Z ⟶ C}
    {k : Z ⟶ Spec (.of (DualNumber ℂ))} (H : IsPullback p k fC dualStructure) :
    letI
```

</details>
<details><summary>Lean: <code>AbelianPetri.restrictionCodim</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/PareschiSplit.lean#L83">PareschiSplit.lean:83</a>)</summary>

```lean
theorem restrictionCodim {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (t : Γ(L, ⊤)) [IsCurve ℂ (curveOf X L t)] : RestrictionCodim L t
```

</details>
<details><summary>Lean: <code>AbelianPetri.linearZero_flat</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/PareschiExplicit.lean#L268">PareschiExplicit.lean:268</a>)</summary>

```lean
theorem linearZero_flat [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left]
    (t s : Γ(L, ⊤)) (ht : t ≠ 0) :
    Flat ((linearZero X L t s).subschemeι ≫ pullback.snd X.hom dualStructure)
```

</details>
<details><summary>Lean: <code>AbelianPetri.pareschi18For_of_explicit</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/PareschiExplicit.lean#L652">PareschiExplicit.lean:652</a>)</summary>

```lean
theorem pareschi18For_of_explicit (h : Pareschi18Explicit X L n) :
    Sard.Pareschi18For X L n (Sard.linOrTriv X L)
```

</details>
<details><summary>Lean: <code>AbelianPetri.degreeBound</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/SardDegree.lean#L162">SardDegree.lean:162</a>)</summary>

```lean
theorem degreeBound : DegreeBound
```

</details>
<details><summary>Lean: <code>AbelianPetri.lineBundleH0</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/SardLineBundle.lean#L125">SardLineBundle.lean:125</a>)</summary>

```lean
theorem lineBundleH0 (X : Over (Spec (.of ℂ))) (L : X.left.Modules) : LineBundleH0 X L
```

</details>
<details><summary>Lean: <code>AbelianPetri.nu_separates</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/NormalSections.lean#L79">NormalSections.lean:79</a>)</summary>

```lean
theorem nu_separates (α : normalBundle L t ≅ omegaC L t)
    (η : cohomologyOverField ℂ (curveOf X L t) (structureModule _) 1) (hη : η ≠ 0) :
    ∃ u, nu L t α u η ≠ 0
```

</details>
<details><summary>Lean: <code>AbelianPetri.normalIsCanonical</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/CanonicalNormal.lean#L33">CanonicalNormal.lean:33</a>)</summary>

```lean
theorem normalIsCanonical (hdim : topologicalKrullDim X.left = 2) : NormalIsCanonical X L
```

</details>
<details><summary>Lean: <code>AbelianPetri.liftAtSmoothPoint</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/SardDecomposition.lean#L417">SardDecomposition.lean:417</a>)</summary>

```lean
theorem liftAtSmoothPoint : LiftAtSmoothPoint
```

</details>
<details><summary>Lean: <code>AbelianPetri.existsSmoothPiece</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/SardStrata.lean#L215">SardStrata.lean:215</a>)</summary>

```lean
theorem existsSmoothPiece : ExistsSmoothPiece
```

</details>

<a id="sard"></a>

### Theorem (The Brill–Noether strata over $`L`$)

Over the smooth locus of $`|L|`$ (open) the relative Picard atlas is the Hilbert scheme of divisors of
degree $`d + 2n`$ of the universal curve, twisted by $`L^{-1}`$, with a Poincaré family whose fibre at
$`(c, D)`$ is $`\mathcal{O}_{C_c}(D)`$ and whose $`h^0`$ on each fibre is $`h^0(D)`$. On each stratum
$`h^0 = r + 1`$, base-point freeness is open and the failure of the Petri map is cut out by minors.

$`H^0`$ of a proper flat family is the kernel of a matrix natural in the base. Base-point freeness:
the frames of the free kernel span every fibre, and their common zeros have closed image under the
proper map. Petri: multiplication of sections is a matrix in kernel coordinates, compatible with
base change (through $`f^*(A \otimes B) \cong f^*A \otimes f^*B`$ along a composite), and the
complementary family $`\mathcal{A}^\vee \otimes \mathrm{pr}_X^*L`$ has class $`K_C - A`$ on every curve.

> **Proved.**
>
> CA: `openSmoothLocus`: `5xkTtUbLPYXL8mnZBcoBBDvAYhiS6ZUC38TMfrjWFDNq` (proved); `openPicardAtlas`: `6osKdUf3yZWQ16zyawFX5iUQfKE2ihZ6WwUC5ZMxwtJE` (proved); `openBPFOpenOnStratum`: `DgZ1quYaRKezpVsVuHJefJgN8rZYrA6ucx74TqMNfLBg` (proved); `openPetriClosedOnStratum`: `5NvLJNPZEu783q5mmb4yKVcxqBpmg43AWx5jbXzHxBnA` (proved)

<details><summary>Lean: <code>AbelianPetri.openSmoothLocus</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/BNStrata.lean#L2192">BNStrata.lean:2192</a>)</summary>

```lean
theorem openSmoothLocus : OpenSmoothLocus
```

</details>
<details><summary>Lean: <code>AbelianPetri.openPicardAtlas</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/BNStrata.lean#L2203">BNStrata.lean:2203</a>)</summary>

```lean
theorem openPicardAtlas : OpenPicardAtlas
```

</details>
<details><summary>Lean: <code>AbelianPetri.fibreH0EqH0</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/BNStrata.lean#L475">BNStrata.lean:475</a>)</summary>

```lean
theorem fibreH0EqH0 [Stacks.Ample.IsInvertibleModule X.left L] : FibreH0EqH0 X L n
```

</details>
<details><summary>Lean: <code>AbelianPetri.openBPFOpenOnStratum</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/BPFOpen.lean#L1119">BPFOpen.lean:1119</a>)</summary>

```lean
theorem openBPFOpenOnStratum : OpenBPFOpenOnStratum
```

</details>
<details><summary>Lean: <code>AbelianPetri.fibreNV_locally_open</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/BPFOpen.lean#L843">BPFOpen.lean:843</a>)</summary>

```lean
theorem fibreNV_locally_open {S P : Scheme.{0}} [IsLocallyNoetherian S] (q : P ⟶ S) [IsProper q]
    [Flat q] (F : P.Modules) [Stacks.Ample.IsInvertibleModule P F] (r : ℕ)
    (w : Spec (.of ℂ) ⟶ S)
    (hst : Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd q w)
      ((Scheme.Modules.pullback (pullback.fst q w)).obj F) 0) = r + 1)
    (hP : FibreNV q F w) :
    ∃ V : Set S, IsOpen V ∧ (∀ x, w x ∈ V) ∧ ∀ w' : Spec (.of ℂ) ⟶ S,
      Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd q w')
        ((Scheme.Modules.pullback (pullback.fst q w')).obj F) 0) = r + 1 →
      (∃ x, w' x ∈ V) → FibreNV q F w'
```

</details>
<details><summary>Lean: <code>AbelianPetri.kernelMulModelHolds'</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/Petri/KernelMul.lean#L658">Petri/KernelMul.lean:658</a>)</summary>

```lean
theorem kernelMulModelHolds' : KernelMulModelHolds
```

</details>
<details><summary>Lean: <code>AbelianPetri.openPetriClosedOnStratum</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/Petri/MainProof.lean#L23">Petri/MainProof.lean:23</a>)</summary>

```lean
theorem openPetriClosedOnStratum : OpenPetriClosedOnStratum
```

</details>

<a id="par18"></a>

### Theorem (Prop. 1.8 [Pareschi])

For $`C = V(t)`$ smooth and the two families of first-order deformations of $`C`$ in $`X`$, the linear
ones $`V(t + \varepsilon s)`$ with normal section $`s|_C`$ and the translations by a tangent vector
$`\xi`$ with normal section $`n_T(\xi)`$: if $`A`$ extends with all its sections along the deformation
with normal section $`u`$, then $`\nu(u)`$ vanishes on the image of $`\delta(C, A)`$; and the
$`n_T(\xi)`$ are independent modulo $`H^0(L)|_C`$, which has codimension at most 2 in $`H^0(N_C)`$.

The restriction of $`A`$ to the first-order curve splits: $`\varepsilon`$-sequences on $`C[\varepsilon]`$,
the projection formula, and a translation twists the restriction by $`\varepsilon`$ times its normal
section. Independence: $`n_T`$ is linear (a two-parameter decomposition over
$`\mathbb{C}[\varepsilon_1, \varepsilon_2]`$) and $`T_0K(L) = 0`$.

> **Proved.**
>
> CA: `openPareschi18Vanishing`: `7dvwNotjczT1gDeLnzxeZwgo5Nc86gJK768NBEd4c3v9` (proved); `openPareschi18Split`: `3oEFY1E17aQkem5HzMw7TvjtuAvdVqPMfos6tRi2Ruug` (proved)

<details><summary>Lean: <code>AbelianPetri.openPareschi18Vanishing</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/Pareschi/Vanishing.lean#L32">Pareschi/Vanishing.lean:32</a>)</summary>

```lean
theorem openPareschi18Vanishing : OpenPareschi18Vanishing
```

</details>
<details><summary>Lean: <code>AbelianPetri.openPareschi18Split</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/Pareschi/Vanishing.lean#L58">Pareschi/Vanishing.lean:58</a>)</summary>

```lean
theorem openPareschi18Split : OpenPareschi18Split
```

</details>
<details><summary>Lean: <code>AbelianPetri.nTransAdd</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e4f20b81c07aefb1a0d6ff017e643a8a729148c9/AbelianPetri/TwoParam.lean#L463">TwoParam.lean:463</a>)</summary>

```lean
theorem nTransAdd [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L] :
    NTransAdd L
```

</details>

---
*Generated from [AbelianPetri@e4f20b81](https://github.com/marcellop71/AbelianPetri/tree/e4f20b81c07aefb1a0d6ff017e643a8a729148c9) by `wiki/build.py`. Do not edit here: edit `wiki/pages/` in the repository.*
