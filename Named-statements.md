# The named statements

These four propositions are what the theorem still rests on. Everything else is proved:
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
$`N`$ on $`C`$ (both [proved](Results#cs)). The statement: $`N`$ is a line bundle with
$`N \otimes A \cong L|_C`$; classically $`\mathcal{E}xt^1(i_*A, \mathcal{O}_X) \cong i_*(A^\vee \otimes K_C)`$ (p. 8, §3). Then
$`0 \to \mathcal{O}_X^h \to E_{C,A} \to i_*(A^\vee \otimes K_C) \to 0`$ is exact.

> **Named statement**, not yet proved.
>
> CA: `OpenCokernelClass`: `6kFX9rZA1UtJTL6tWMc1TieceDmJhMu1Bsuu4cuHaQYk` (open)

<details><summary>Lean: <code>AbelianPetri.CokernelClass</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/33c84ebb83c282275161ddbeb7b29b6ddb636072/AbelianPetri/CokernelImage.lean#L293">CokernelImage.lean:293</a>)</summary>

```lean
def CokernelClass (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s →
    ∀ (N : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules),
      Nonempty ((Scheme.Modules.pushforward (curveι L t)).obj N ≅ cokernel (lmIota _ s)) →
    ∃ (hN : Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property N)
      (hM : Stacks.SheafOfModules.IsInvertible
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

The infinitesimal criterion is proved from three statements ([below](Results#l110)).

<a id="bert"></a>

### Named statement (The linear system)

For $`n \ge 3`$, $`|L|`$ has no base points; for $`n = 2`$, the generic $`C \in |L|`$ is smooth (there
$`|L|`$ has 4 base points, at which the members meet transversally). Bertini in characteristic 0
for a base-point-free system is [proved](Results#bert), so for $`n \ge 3`$ the generic
$`C \in |L|`$ is smooth of genus $`n + 1`$.

> **Named statement**, not yet proved.
>
> CA: `OpenBertiniInput`: `4pnXyLsLPUjANzijj9XukAqq9kwDdLdEisDjmg36Lhb1` (open)

<details><summary>Lean: <code>AbelianPetri.BertiniInput</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/33c84ebb83c282275161ddbeb7b29b6ddb636072/AbelianPetri/CharZeroBertini.lean#L877">CharZeroBertini.lean:877</a>)</summary>

```lean
def BertiniInput (X : Over (Spec (.of ℂ))) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  (3 ≤ n → LinearSystemBasePointFree X L) ∧ (n = 2 → InfBN.SmoothGenerically X L n)
```

</details>

<a id="sard"></a>

### Named statement (Cor. 1.9, the family half)

If the Petri map fails to be injective on a Zariski-dense set of curves $`C \in |L|`$, there is a
failing $`(C, A)`$ at which every first-order deformation of $`C`$ in $`X`$ carries $`A`$ along with all
its sections. (A smooth point of a component of $`W^r_d`$ dominating the curves; the deformations
include the translates of $`C`$, which $`|L|`$ alone does not reach.)

> **Named statement**, not yet proved.
>
> CA: `OpenSardStep`: `31LR4hMeMFxaKuJj1r5tspU787iv7BQGEsn9cdBoLwmA` (open)

<details><summary>Lean: <code>AbelianPetri.SardStep</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/33c84ebb83c282275161ddbeb7b29b6ddb636072/AbelianPetri/InfinitesimalProof.lean#L119">InfinitesimalProof.lean:119</a>)</summary>

```lean
def SardStep (n : ℕ) : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → FailureDense X L n b →
  ∃ t : Γ(L, ⊤), IsSmoothCurveOfGenus X L t (n + 1) ∧
    ∃ (_ : IsProper (curveOf X L t)) (_ : Smooth (curveOf X L t)) (_ : IsCurve ℂ (curveOf X L t))
      (_ : IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
      (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
      IsCanonicalDivisor (curveOf X L t) K ∧ IsBasePointFree (curveOf X L t) D ∧
      2 ≤ h0 (curveOf X L t) D ∧ divDeg D < n ∧
      ¬ Function.Injective (petriMap (curveOf X L t) D K) ∧
      ∀ v : EmbeddedFirstOrder X L t, ExtendsWithSections v D
```

</details>

<a id="par"></a>

### Named statement (Prop. 1.8 [Pareschi])

A normal section $`u \in H^0(C, N_C)`$, $`N_C = L|_C \cong K_C`$, gives a first-order deformation
$`V(t + \varepsilon\tilde u)`$ of $`C`$ in $`X`$. If $`A`$ extends along it with all its sections, then
$`\nu(u)`$ vanishes on the image of $`\delta(C, A)`$, where
$`\nu \colon H^0(N_C) \cong H^0(K_C) \cong H^1(\mathcal{O}_C)^\vee`$ is Serre duality. Since $`\nu`$ is
an isomorphism ([proved](Results#l110)), a $`w`$ with $`\delta(C, A)\,w \ne 0`$ gives a deformation
along which $`A`$ does not extend.

> **Named statement**, not yet proved.
>
> CA: `OpenPareschi18Normal`: `547Nj43iEBVMtr32wtyPGL7Jw9h3PG35sDMrcQPfQ3gC` (open)

<details><summary>Lean: <code>AbelianPetri.Pareschi18Normal</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/33c84ebb83c282275161ddbeb7b29b6ddb636072/AbelianPetri/NormalSections.lean#L106">NormalSections.lean:106</a>)</summary>

```lean
def Pareschi18Normal (n : ℕ) : Prop :=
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
      ∀ u, ExtendsWithSections (deform u) D → ∀ w, nu L t α u (c.delta d w) = 0
```

</details>

---
*Generated from [AbelianPetri@33c84ebb](https://github.com/marcellop71/AbelianPetri/tree/33c84ebb83c282275161ddbeb7b29b6ddb636072) by `wiki/build.py`. Do not edit here: edit `wiki/pages/` in the repository.*
