# Content addresses

[CA](https://github.com/proofinity-it/CA) gives every Lean 4 declaration an address computed from
what it states rather than from its name, file or repository: the statement id hashes the
elaborated statement, with every constant it mentions addressed the same way. A rename, a move or
a new proof leaves it unchanged; two projects stating the same proposition reach the same address
without coordinating.

`lake build` writes the project's registry to `registry/`: for each published declaration its
statement id, its statement as a unit anyone can re-hash without Lean, and its status. The
theorem, `mainTheorem_of_openPoints`, is recorded as **conditional** on the 14 named statements,
each closed over the setting as an **open point**. When one of them is proved, here or in another
project stating it over the same definitions, the status follows from the ids alone.

| declaration | status | statement id |
|---|---|---|
| [Paris 2000](Home#main) | conditional on 9 open points | `E8qVQHisZwucembZFw6vieuNVY6egbHabHvUDubG7F8J` |
| `openLMStability_of` | conditional on 2 open points | `FVZT1p5hEhFQJnUB1cp22jrfaDbP9rKoJr2rkXZPnrbj` |
| `openLMStableE_of` | conditional on 1 open points | `5URGNACLy34Z4jy1kRaKb1zPU2V8cgrwWL12TYTDDo7i` |
| `OpenBogomolovSemistable` | open | `HUqL5fQXrazqWaDEbMgaW1nMCJq7bDEqaVDXSUAuFJv4` |
| `OpenCanonicalMap` | open | `GndjDM2jZPMAA6YVqE14VJbMR8EHuQ7oxJoNha3hTrYo` |
| `OpenDegreeDivisible` | open | `ETWnFtJzczG3Lw16pQmfz2XQL16Nk9hSpBifxB6WdKM1` |
| `OpenExtensionStable` | open | `2h8neUPkzUiumtdANS5iRdDMmViKM7QA6UXfMM92WXVJ` |
| `OpenFlatInTrivial` | open | `DjC6ytQuwvEs6CAji8ZThQH79cyvtD53SGKGNhif2Qsq` |
| `OpenInfinitesimalCriterion` | open | `9Y8R3hLr8onsh9ZyAPBV2yNDgfapZLKEGnpDygvPVZtC` |
| `OpenLMStability` | open | `2PiLquc8oTsRixXtfkjjEKzjKsM4HNLiGyjrWTa3YhVE` |
| `OpenLMStableE` | open | `A4tBrwDqgxaFcRbSdVWpLJJjzhBtTZUmLfkEEzzk5CTR` |
| `OpenMukaiKernelHomogeneous` | open | `5KYqAWCZj8iiLqMKpF8injgiK4SFsL78aKkAxhhh4Y1t` |
| `OpenProp314` | open | `7eACJAR8zxwEFt6FppCosBpGM4UXrf8rMmmb1QGaso4A` |
| `OpenProp315` | open | `BgdbtKsqAHy6D7qCgJmj5QEHTF4Y7Ag1yECnhNN3ae7c` |
| `LMDualAlgebra.nonempty_ker_linearEquiv_of_surjective` | proved | `4KHRvmvC5Ysw3SEeS3sXoW2xkxBt3dCC1qJs3Kw9AkNa` |
| `OpenChiStructureZero` | proved | `5DFxa48LkbpYD33aDHJ9xDLwWp5rFqBo3vHZh9HpMXwC` |
| `OpenH1StructureTwo` | proved | `8rstBkfRZF56x7EaijckA4HAt23MgD1B5Gf9havGpuPX` |
| `OpenHomCount` | proved | `54E5yoXkQX7b2kBbJHHkHHvMaASfSAXH3tLt1K1gJZ9Y` |
| `OpenImageOnCurve` | proved | `BvEyNF3GVdTVrLfanXaFdZVV2ZUY5zRAiDj3KkgurHZE` |
| `OpenLMGeneration` | proved | `35KzbdJxz9S1h8eLi778QWiivsqYcdh6YTBPyytZsM7s` |
| [Adjunction](Results#r-adj) | proved | `9t7yZFvAcmunX4RiuLTgUtwQtXCkxAZTyEZHaXTfbyTT` |
| `basePointRemoval` | proved | `CjTHWFgHC7BfdG5ZPehQGKM5sWYDn2ZCZeEMrT1qQRd6` |
| [Bogomolov for stable sheaves](The-argument#bogomolov) | proved | `2wNyA595r4rwrHW69DQPWGEy3wYkhJzjUBJ5GAEdD5Yu` |
| [The Euler characteristic of the structure sheaf](Results#chi) | proved | `FXmCttEyPU18Eux4KoVtAjMJgJduhEFp5KgKPpqFuJjp` |
| [The Euler characteristic of the structure sheaf](Results#r-chi) | proved | `GEQMAMY9Wt5pTyY7kaTjVx7fiePspCidn3qZ8aQs1WDN` |
| [Serre duality for vector bundles](Results#r-bundle) | proved | `2a11gM9mjVHAaVfeg3nzZ2RGyRn2CaCPCRT8RexNFJpu` |
| [χ(L) = h⁰(L)](Results#r-chih0) | proved | `5X3L2N9JPSe5tkM7ChPRJjv58tQTqjWyx1DzL3La72xn` |
| `chi_lmE` | proved | `6qjdHDvFukox6wDG8dyfdAkBE6i7VSv4NBahjoj1BdBH` |
| [The Euler characteristic of the structure sheaf](Results#r-chi) | proved | `Cbo3VkGBsAH4WL3ioJr1KGF175jFGTSTrUYv33LiJwaG` |
| [Degree on the curve](Results#r-curvedeg) | proved | `8mR4oc7HmNmstXBqqNZJDXfGPi21NMD2etJFCP7d9Jx2` |
| [Quotients on the curve](Results#r-quot) | proved | `GL6VxLjMMYdtrpKPz7xALjvaVieW1pah1qj1CgRuRzvq` |
| [The invariants of $`E`$ (Prop. 2.1)](Results#lminv) | proved | `EWsz8HGpisGU6xnjrmoQW14qNE8b8EZ5t6YRniDHSHqt` |
| [Elementary modification](The-argument#elem) | proved | `DXMqWJxNApFQM3DJpMf7snngS6YTY6bmT6pEuJhmgEA2` |
| [The evaluation map is onto](Results#r-evalepi) | proved | `9ngBvz4L2Wd1ou3YAs2oGC26jBXSirVdacFhhBNnhCbR` |
| [A base-point-free divisor generates its line bundle](Results#r-gen) | proved | `BiLR47D7Bgh8r7myL4UkEaQTsmzSH42icKEcH4HjpMvN` |
| [The Euler characteristic of the structure sheaf](Results#chi) | proved | `4pEBoVug4C1WeSCiw2LWxQUfS9LAiDcc5bqWK3o7dS8a` |
| [Serre duality for vector bundles](Results#r-bundle) | proved | `FJ7PgLCkYkXdT8crTigZyT463zwPqwa4earMDg6EuLQm` |
| [Counting homomorphisms (§3)](Results#count) | proved | `Hxitejr8u3AubVdx6JaXuPsL3Aq5ggwN5FnfwiejN8bc` |
| [The base case on the generic curve](The-argument#genericpetri) | proved | `CWjaJptAwEiB8rtkprj6UhdshyfPTq96Wyu8avH2bPwC` |
| `h1StructureTwo` | proved | `DJUKHdApFzodEcA3xCHFfCUNynSZpLUcwUgkBXq9vFTX` |
| [The Euler characteristic of the structure sheaf](Results#r-chi) | proved | `HqohFgthu2NcSn8MXjsn5HYUFNCccKKn8ftkKBYas7U6` |
| [Counting homomorphisms (§3)](Results#count) | proved | `G8YhWpL5mPPYQTqxjypDnwMHEQXoLG9qiXSBvABVUXSU` |
| [Homomorphisms from homogeneous kernels](The-argument#homkernels) | proved | `C7M69xmmsWa74oQQTjEgHgjAWj45dazW2VUMfowomGJx` |
| [One homomorphism to the curve](The-argument#homone) | proved | `4VQ3xsCHeCz5SWZ5V8W7JQpPRPrGQsrM9QeZDhvgcJxk` |
| [The image on the curve (Prop. 3.1)](Results#image) | proved | `Djaj7EsQU7G9pXZXFA1ApWoFySthDnHYbLQtDKEHhEpD` |
| [The invariants of $`E`$ (Prop. 2.1)](Results#lminv) | proved | `AqweKooy8f3uKS6kE6G5KvhkdgptT5SQ6ar6Z2gF8hE9` |
| [Serre duality for vector bundles](Results#r-bundle) | proved | `FaDmqbeao7ZMwwGWovsTAxaGADhoiggziduah5AUX3yK` |
| [Prop. 2.1: $`E`$ is stable](Results#lmstab) | proved | `6Jv8XccisEd5rxoFywxkMTasnqrGaDSre2t7h9XhVAfH` |
| [Prop. 2.1, the Lazarsfeld–Mukai sheaf is stable](The-argument#lmstab) | proved | `7uZUHS2sGD3mXLbPBCEaYuiSgC3a3kwXWJqzsEVdGp6o` |
| [The Lazarsfeld–Mukai kernel](The-argument#lmkernel) | proved | `AshGSd1Tv3uWEFbT61bbRtiwY4WFPTuLEYuPnebasR6m` |
| [The invariants of $`E`$ (Prop. 2.1)](Results#lminv) | proved | `2jJtwE2v2tibsARJzJ5LxaFh38KfKc3ag2BpGpb5bYzY` |
| `lmE_invariants` | proved | `AczN2YWkhDcT6VyBvvKiAQLXdpUcYqWRpxea85tLZPkG` |
| [Global generation by a basis (Costruzione, p. 8)](Results#gen) | proved | `8xmFAsghP714mTim2q2mYDPCkSAjzDuBDc1ZCjGvYMYf` |
| [No flat subsheaf](The-argument#noflat) | proved | `J2PPhuHz1XNPhLipiTfvvKQcP3JtQRGF7ANW7DVQegJp` |
| [Prop. 2.1: $`E`$ is stable](Results#lmstab) | proved | `969KmT6G2Nqr1YFYjJHeyEpd43DaSQMRvJjBo6DzvtYS` |
| [The invariants of $`E`$ (Prop. 2.1)](Results#lminv) | proved | `5pmQezN2J61XDurSwGSy5PAZHzH23SvXdZHQ9D7DjNen` |
| `mainTheorem_of_38` | proved | `CA5Z3LG8wmspapPAYwjKHxtFhRERW5vtiEKju7kxL7vg` |
| `mainTheorem_of_39` | proved | `qvTnrDmd4hQWnvqAaBmw1pGHRyxGoe7Aym92NTTdZ7o` |
| `mainTheorem_of_40` | proved | `J9j1fEmv5uSpTGFxRcPTt5pKM7e84UKNqS4APcQh7vmK` |
| `mainTheorem_of_41` | proved | `BkALdicpAQUebC1egQoZEPVFsoxJai77MSrB5UMWcVj` |
| `mainTheorem_of_42` | proved | `DRiyVM1aYuKgE5erWWLYxt7jrBgqKTMxpLUaV6rTJJTA` |
| `mainTheorem_of_43` | proved | `EZnN2WmvbwCyJQdWcgAXRHymWrDSmotbRLRBPPY1FHJA` |
| [Injective endomorphisms](Results#r-monoend) | proved | `5F7mkdKhmPS868NCS6fkFyFXXRKBKe9VfUmoyLovqVJe` |
| [The zero section is not a curve](Notes-on-the-thesis#zero) | proved | `5vj85smGtFxCdfoxvNGvQQEuHApZDXLa5r4HCEDEzxZR` |
| `openChiStructureZero` | proved | `F8RDLWmM8Kior6eH2y7bajxsCWEFCGvUyweDBonCBnfW` |
| `openChiStructureZero_of_h1` | conditional on 1 open points | `C2SEGbunhzN7XmeKrgthrQRb2t6wAJg3P1QWPehQybxn` |
| `openH1StructureTwo` | proved | `HHiWHR3DmTSPjqDyVvVrgmVyzVuFUHwoo3XQt35QUeSu` |
| `openHomCount` | proved | `6YTUeHDPxFUyeJxvCjc6FZ2ZDdVT14qDDBg6CeYoHZY9` |
| `openImageOnCurve` | proved | `9zLZNp3fpRwmyNvGpp1yrfd38HngngyTw92oitCycDHw` |
| `openLMGeneration` | proved | `m6UQ9BhQEsiGWpTRSxRAn9kxTubdLwbSxMUTYad5o5F` |
| [Part 1, Cor. 2.2](The-argument#part1) | proved | `CpVJQiphfzPFoMS15PAwrTVrvPABHk7X4ePfZzmCYbCx` |
| [Part 2, Prop. 3.2](The-argument#part2) | proved | `EM2Cjvs2hYxke9ouzjeLzDMx3rvFB5YsqrsQqeRGFaEN` |
| [Reduction to the base case](Results#r-basecase) | proved | `DUf8Y7cbEDFBTsxP7DeQQqQhmtFMtbzvSVGg5QhNHKZk` |
| [Prop. 3.1](The-argument#prop31) | proved | `XbqmyLStZyL9E2cH3ZnjZQFxNmLAH2eWx3X7cehRk5k` |
| [Prop. 3.3](The-argument#prop33) | proved | `4K4ewRtvkZktSgMwz7juW2yEq5xdyRZmckHrokSpQxut` |
| `rk_dual` | proved | `87AUUZxR53E5DWfBFDWFKfTXLkeTzdnHWKouVRXkD4KM` |
| `rk_dualSheaf_of_isCoherent` | proved | `hZCrcTgTduxH4o6Tqg7DzdNM9t5cufo4eBVw41UdBKo` |
| `rrSpaceFinite` | proved | `9cKM9U4ffL6e6XVFc72JLfwTcf5YXUwgmAkBDwF1QWX2` |
| [Stable sheaves are simple](Results#r-simple) | proved | `Fq4q2unhdk5g95CQAZbD8s3a7y45uffJDfCEE9bGvVmx` |
| [Torsion sheaves have non-negative degree](Results#r-torsion) | proved | `CAnEseQBxiS9FpN2VG9ALEQgTFseagNrd4ao5by2pYHW` |
| [Trivial sheaves are semistable](Results#r-trivial) | proved | `949FfJP5RMnvia1zkEtgptkjAFNqBJpbpJXVGWjhi1Fq` |
| [Adjunction](Results#r-adj) | definition | `4NoqPdGLXf1z3wHFFoe4oPWJvCZR6kpRDvZSPK1RNGzA` |
| [Bogomolov for stable sheaves](The-argument#bogomolov) | definition | `C1p8qNSUM9JZzbMfVUYhGjVLsJMYripXPrmQsyLnaTJa` |
| [Degree on the curve](Results#r-curvedeg) | definition | `C1p8qNSUM9JZzbMfVUYhGjVLsJMYripXPrmQsyLnaTJa` |
| [Quotients on the curve](Results#r-quot) | definition | `C1p8qNSUM9JZzbMfVUYhGjVLsJMYripXPrmQsyLnaTJa` |
| [Elementary modification](The-argument#elem) | definition | `HBLGdrnzJKETcbVPKiehzaJPHp1cshkamugx6LyJxn9k` |
| [The base case on the generic curve](The-argument#genericpetri) | definition | `4NoqPdGLXf1z3wHFFoe4oPWJvCZR6kpRDvZSPK1RNGzA` |
| [Homomorphisms from homogeneous kernels](The-argument#homkernels) | definition | `6BEbuna1Vgby3nasWdrhi1B8sLyq1cMCQWSJjzAXsZyW` |
| [One homomorphism to the curve](The-argument#homone) | definition | `4NoqPdGLXf1z3wHFFoe4oPWJvCZR6kpRDvZSPK1RNGzA` |
| [The Lazarsfeld–Mukai kernel](The-argument#lmkernel) | definition | `HBLGdrnzJKETcbVPKiehzaJPHp1cshkamugx6LyJxn9k` |
| [No flat subsheaf](The-argument#noflat) | definition | `C1p8qNSUM9JZzbMfVUYhGjVLsJMYripXPrmQsyLnaTJa` |
| [Prop. 2.1, the Lazarsfeld–Mukai sheaf is stable](The-argument#lmstab) | definition | `HBLGdrnzJKETcbVPKiehzaJPHp1cshkamugx6LyJxn9k` |
| [Paris 2000](Home#main) | definition | `GVr72fsMAoYU33ezD1T7BEtfxoSdQp5mvV2RhUcUdSNB` |
| [Injective endomorphisms](Results#r-monoend) | definition | `HB69xmkP1QcNRUHrQr2gMTKbE76f7CV4frp6MYJvJjE6` |
| [Stable sheaves are simple](Results#r-simple) | definition | `C1p8qNSUM9JZzbMfVUYhGjVLsJMYripXPrmQsyLnaTJa` |
| [Torsion sheaves have non-negative degree](Results#r-torsion) | definition | `C1p8qNSUM9JZzbMfVUYhGjVLsJMYripXPrmQsyLnaTJa` |
| [Trivial sheaves are semistable](Results#r-trivial) | definition | `C1p8qNSUM9JZzbMfVUYhGjVLsJMYripXPrmQsyLnaTJa` |
| [Counting homomorphisms (§3)](Results#count) | definition | `HzfrwGYzeNJPyMe9UDUQwKvhgUw54mYGuoghAym5m7Fy` |

---
*Generated from [AbelianPetri@3c1d9b5e](https://github.com/marcellop71/AbelianPetri/tree/3c1d9b5e836c4c4f6d98c146ef21d4f5c4d28479) by `wiki/build.py`. Do not edit here: edit `wiki/pages/` in the repository.*
