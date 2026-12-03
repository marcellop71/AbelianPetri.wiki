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
$`E^\vee \subset H^0(A) \otimes \mathcal{O}_X`$, which is injective ([proved](Results#cs)), has cokernel
$`i_*N`$ for a line bundle $`N`$ on $`C`$ with $`N \otimes A \cong L|_C`$; classically
$`\mathcal{E}xt^1(i_*A, \mathcal{O}_X) \cong i_*(A^\vee \otimes K_C)`$ (p. 8, §3). Then
$`0 \to \mathcal{O}_X^h \to E_{C,A} \to i_*(A^\vee \otimes K_C) \to 0`$ is exact.

> **Named statement**, not yet proved.
>
> CA: `OpenCokernelOnCurve`: `BErxECd1XUEGBJ4ZhDA9VbBDgFCwgjBWNMBvpR3AgszW` (open)

<details><summary>Lean: <code>AbelianPetri.CokernelOnCurve</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e246d13bb7d4bbc7588e71ceea90e296e664ebca/AbelianPetri/CanonicalSequenceProof.lean#L305">CanonicalSequenceProof.lean:305</a>)</summary>

```lean
def CokernelOnCurve (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s →
    ∃ (N : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
      (hN : Stacks.SheafOfModules.IsInvertible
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
          Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) ∧
      Nonempty (cokernel (lmIota _ s) ≅ (Scheme.Modules.pushforward (curveι L t)).obj N)
```

</details>

## Chapter 1

The infinitesimal criterion is proved from three statements ([below](Results#l110)).

<a id="bert"></a>

### Named statement (Bertini for the linear system)

The generic $`C \in |L|`$ is smooth, of genus $`n + 1`$.

> **Named statement**, not yet proved.
>
> CA: `OpenSmoothGenerically`: `9NXxDvYSWqiafkzP5jPBjKLoGtbjX2ebhGaN8ESs6G2k` (open)

<details><summary>Lean: <code>AbelianPetri.SmoothGenerically</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e246d13bb7d4bbc7588e71ceea90e296e664ebca/AbelianPetri/InfinitesimalProof.lean#L111">InfinitesimalProof.lean:111</a>)</summary>

```lean
def SmoothGenerically (n : ℕ) : Prop :=
  Generically X L n (fun t => IsSmoothCurveOfGenus X L t (n + 1))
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

<details><summary>Lean: <code>AbelianPetri.SardStep</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e246d13bb7d4bbc7588e71ceea90e296e664ebca/AbelianPetri/InfinitesimalProof.lean#L119">InfinitesimalProof.lean:119</a>)</summary>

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

If $`w \in \ker \mu_0`$ has $`\delta(C, A)\,w \ne 0`$, some first-order deformation of $`C`$ in $`X`$
does not carry $`A`$ with its sections.

> **Named statement**, not yet proved.
>
> CA: `OpenPareschi18`: `3fAjExDgwoxZsrxqwTQwzne2P4t9Bri5Qk73ZM35svJM` (open)

<details><summary>Lean: <code>AbelianPetri.Pareschi18</code> (<a href="https://github.com/marcellop71/AbelianPetri/blob/e246d13bb7d4bbc7588e71ceea90e296e664ebca/AbelianPetri/InfinitesimalProof.lean#L136">InfinitesimalProof.lean:136</a>)</summary>

```lean
def Pareschi18 (n : ℕ) : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    2 ≤ h0 (curveOf X L t) D → divDeg D < n →
    ∀ s, IsLMData L t D s →
    ∃ (c : Costruzione L t D K s) (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
        cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1),
      Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d ∧
      ∀ w, c.delta d w ≠ 0 → ∃ v : EmbeddedFirstOrder X L t, ¬ ExtendsWithSections v D
```

</details>

---
*Generated from [AbelianPetri@e246d13b](https://github.com/marcellop71/AbelianPetri/tree/e246d13bb7d4bbc7588e71ceea90e296e664ebca) by `wiki/build.py`. Do not edit here: edit `wiki/pages/` in the repository.*
