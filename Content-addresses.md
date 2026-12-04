# Content addresses

[CA](https://github.com/proofinity-it/CA) gives every Lean 4 declaration an address computed from
what it states rather than from its name, file or repository: the statement id hashes the
elaborated statement, with every constant it mentions addressed the same way. A rename, a move or
a new proof leaves it unchanged; two projects stating the same proposition reach the same address
without coordinating.

`lake build` writes the project's registry to `registry/`: for each published declaration its
statement id, its statement as a unit anyone can re-hash without Lean, and its status. The
theorem, `mainTheorem_of_petriClosed`, `mainTheorem`, is recorded as **proved** (no open point is reached),
each closed over the setting as an **open point**. When one of them is proved, here or in another
project stating it over the same definitions, the status follows from the ids alone.

| declaration | status | statement id |
|---|---|---|
| `CanSeq.TwistFam.twistFamily_of_stalkTwistRelation` | conditional on 1 open points | `CFYoLAEQFLZxDJrXvdfdT7zi2jo9VQ4EpoigL4mqvey6` |
| `mainTheorem_of_openPoints_baseLocus` | conditional on 7 open points | `4wg3yz6yyN9nw1Qzqnytzsv1Qim7EAgcCe6Jh7DE9tws` |
| `mainTheorem_of_openPoints_bertini` | conditional on 6 open points | `2NtrDDFKS5MFpmifAKDv5DFGEc78tvFaTcUwjtggm71e` |
| `mainTheorem_of_openPoints_bogomolov` | conditional on 3 open points | `DDtj7fyeqLGKLYmDL18Cp15psejwpTwYcV5EKfbTcVQC` |
| `mainTheorem_of_openPoints_chiKernel` | conditional on 3 open points | `3wuyDvUweA8dwahDiHMpK4VaKahjkAhL13jQx7j2qsMy` |
| `mainTheorem_of_openPoints_chiProduct` | conditional on 6 open points | `DuiL15WBzo1NiBRb9cBm1RPozkfA98hTy4QpiZ7rFfMv` |
| `mainTheorem_of_openPoints_class` | conditional on 6 open points | `AiuxhT9RH38LPcggVHVzeyMrKfhmiU7zLn74wXn83puj` |
| `mainTheorem_of_openPoints_classInv` | conditional on 7 open points | `4sMgasFSXvCLxxAKaCm7Aon4GiMdmVwU9TY6N9pBe35K` |
| `mainTheorem_of_openPoints_closed` | conditional on 8 open points | `2tPN7ejcrgs68pTFgY7DmMTLWV49xMnhWh5riDMu3pFu` |
| `mainTheorem_of_openPoints_cokernel` | conditional on 4 open points | `imPymc4ex7Sze7WAq3rrgvFK6abiCoDmfEncmRR2qU1` |
| `mainTheorem_of_openPoints_curveCut` | conditional on 8 open points | `hX7MpWN8aXvSKiFiZjiLM4i7xgixtTUeP8xuqqGWfot` |
| `mainTheorem_of_openPoints_deformations` | conditional on 4 open points | `HqMV2Tnasa3DEyvSHq2JLtSU99rukipbXe1KR1Kbg9WC` |
| `mainTheorem_of_openPoints_family` | conditional on 6 open points | `6eichW3mE9G9dgBxXX3RLsUyEDHUFvy2WZ3Ni7pE5VK2` |
| `mainTheorem_of_openPoints_five` | conditional on 5 open points | `BxWPuVY7Cf3awE7Z3FTjzw7QgwrFmyJmSEKCop7p8uuL` |
| `mainTheorem_of_openPoints_grauert` | conditional on 4 open points | `5Q9iFfGWNZbWZW53VoJ4HsErZm317aVF6S3jAbbDfMxN` |
| `mainTheorem_of_openPoints_kl` | conditional on 8 open points | `5HkrDyXdCe4Spfppwbsgiyri7J2pKpwJeMLA6YZiffke` |
| `mainTheorem_of_openPoints_koszul` | conditional on 11 open points | `2mxyuPSDHuAuAbD7BPi82wBz6HDi7vWmeV9J462NBmxw` |
| `mainTheorem_of_openPoints_length` | conditional on 8 open points | `DJHHTUERQed8Wt4pF3HQrXdQqczHcfUGjj11zkXTz8Sn` |
| `mainTheorem_of_openPoints_normalSpan` | conditional on 8 open points | `GaZnifGJ9bgkRo8EqGzHUSWc23YThhXBi1j6MMYwWrbM` |
| `mainTheorem_of_openPoints_orderChi` | conditional on 7 open points | `8kJ3yyoVKrWkzRyEynUe8MVuMuqn4Xrf9f4STxWznnYc` |
| `mainTheorem_of_openPoints_pairing` | conditional on 8 open points | `4V5yeh7kLty7WyhK2UVMWVkE3upEJNqzauwPbmErsH3P` |
| `mainTheorem_of_openPoints_pieces` | conditional on 9 open points | `4r4UdCzU8aq7D4r6rbVHNRCMwzVXqnFL9kHD2YLc5a8r` |
| `mainTheorem_of_openPoints_sard` | conditional on 4 open points | `9emDoXWyUaLMfBX1tRbV7yTLm1nqhKVzSW1dwZyPjPWY` |
| `mainTheorem_of_openPoints_sequence` | conditional on 3 open points | `AfswTh7A5WQ3stmVAJfxeG1UTciWbM69PHGBw7JXD1J5` |
| `mainTheorem_of_openPoints_six` | conditional on 6 open points | `GRXTXtaWuQeUkwEv8VipbKGtQCKLbyFRXkMnJbj4Atrb` |
| `mainTheorem_of_openPoints_smooth` | conditional on 4 open points | `H4FkEdCtaGvp4KgJdSRuUgrne6F5irjTVxZvoCgRAT4R` |
| `mainTheorem_of_openPoints_stalk` | conditional on 7 open points | `GdbWb6frPJguwSZZz78AptdousiVisQ7hLuTY7Uiy8j` |
| `mainTheorem_of_openPoints_three` | conditional on 3 open points | `91mH8Zjh3dioPvuyGXQJneCaBtikDehmFcVmpczkp5j` |
| `mainTheorem_of_openPoints_twist` | conditional on 9 open points | `5FL9ume7nDrhPHfDzJUBe3RssZeFsvVZUQHRXij4n2Sr` |
| `mainTheorem_of_openPoints_twoTerm` | conditional on 4 open points | `ELQwzhMQV2wwW6gu9M2wgKGYiBwxtfvK7A6jbSUiUy4V` |
| `mainTheorem_of_openPoints_univ` | conditional on 5 open points | `8AEYvMw33DbFeHfXN7TEQKcZWKMQJQ3jAtFThjZhPBKN` |
| `mainTheorem_of_openPoints_zeroScheme` | conditional on 9 open points | `GyhmZA9RX3Ef3XFu9zbAz9GsM3oM8Lfu1PBgw5xfrd5z` |
| `openBaseLengthBound_of` | conditional on 3 open points | `4BD6p7jCc2Uh22sPdFNQGHxzceZZEXfcysVqQ3iSb5A1` |
| `openCanonicalMap_of` | conditional on 2 open points | `5wG4YdVM6psze7JWNcroWWUWhVovksUSugkPpTrsBqdd` |
| `openKLOrderChiLower_of_kunneth_le` | conditional on 2 open points | `6rby4PBTTEuGYqZ9XHQsmptjMfftopaURHhU3mvi982i` |
| `openKLTranslations_of` | conditional on 2 open points | `8ju78iYAZ6SbbfpFZ4k1UnqfhyFABcvSNvGtQHNPRMoN` |
| `openProp315_of` | conditional on 2 open points | `FpGCB19N3TfZ7cg22w4JAQgnxQtyEc5N9RC8uDNJWD2K` |
| `CanSeq.TwistFam.StalkTwistRelation` | open | `DGEQZZQfuTMTqVk3sLBFkQEzpPRcuJcJDmNeFsxMid4C` |
| `OpenBNStratumFamily` | open | `5wLzaAmHmpRmbXCJBKDLKmj9BYiT8qFcc7zbwTQoiVtu` |
| `OpenBaseLengthBound` | open | `7ouUauJ27JptNaHbyFCWCvybhtAAZmTHDMuVjQr9sTtE` |
| `OpenBaseLocus` | open | `EVjENqpQc39DAPqxEA2zRQ3EjrjAxfjPiWcABcUYEK4q` |
| `OpenBertiniInput` | open | `4pnXyLsLPUjANzijj9XukAqq9kwDdLdEisDjmg36Lhb1` |
| `OpenCanonicalMap` | open | `GndjDM2jZPMAA6YVqE14VJbMR8EHuQ7oxJoNha3hTrYo` |
| `OpenCanonicalQuotientOnCurve` | open | `9H3VW8aREAJRhdXEPbpChxoUofSmZRvAZeZVxjGYs87q` |
| `OpenCanonicalSequence` | open | `DJkUAx7bExbP8jx5TAUKgKuGA27bDaFganvQVznUW2Sn` |
| `OpenCokernelClass` | open | `6kFX9rZA1UtJTL6tWMc1TieceDmJhMu1Bsuu4cuHaQYk` |
| `OpenCokernelClassInv` | open | `2Grzq1UqceQYscPKJupDt5F9EipUtGPgVAw2B3RFpfeV` |
| `OpenCokernelOnCurve` | open | `BErxECd1XUEGBJ4ZhDA9VbBDgFCwgjBWNMBvpR3AgszW` |
| `OpenCokernelPairing` | open | `BzMTs2vLJJBYAXALhFEyqyWJ1e5xY8adRwnvPVsy9EML` |
| `OpenExistsBNFamily` | open | `51UG54oPrdAHfCfGoGWoMgBMEimrAMCcC9CCgv3rXDY8` |
| `OpenExistsBNPieces` | open | `FNvhMZhGPJz2w4mFHdEzJw2RCqVnk3b68GxKLm6sn67A` |
| `OpenExistsPiecesWithTangents` | open | `7fuDYV2oQJyZA885Aru7XBRx5qUnrVSzx4kbvDeMq2Zg` |
| `OpenInfinitesimalCriterion` | open | `9Y8R3hLr8onsh9ZyAPBV2yNDgfapZLKEGnpDygvPVZtC` |
| `OpenKLChiKernel` | open | `Dk1H6A8JC41J83WHeahQDJZajjv3MbbLtbWPCZnteSY9` |
| `OpenKLChiKernelLe` | open | `A1poByuYb4HeGAgBKKjPCnib6EptweQaYtCKck591ioe` |
| `OpenKLOrderChi` | open | `22CZRn3ikwsBSG7KQhQGfgKHwoxvFuyqY4PbzxBtpKGT` |
| `OpenKLOrderChiLower` | open | `411goJj92xS5fQ7j4o3HDJUXSnmAJayexihm7BGjWe3d` |
| `OpenKLTranslations` | open | `H7aqK3FE1EqgvPg7XMv8H4XZqHmx1Xob13dJ5dWLkrt1` |
| `OpenKoszulIdentity` | open | `G2PP1NfVnuHV4A5RW2vAzTWoSH1GAsL5hwL8FLdqUJpe` |
| `OpenLMStableE` | open | `A4tBrwDqgxaFcRbSdVWpLJJjzhBtTZUmLfkEEzzk5CTR` |
| `OpenLinearIsDirection` | open | `GUJKP8eBMpeF5uW7EdpjH23ZDonmQMGs1nan1XLwd5fa` |
| `OpenMukaiKernelHomogeneous` | open | `5KYqAWCZj8iiLqMKpF8injgiK4SFsL78aKkAxhhh4Y1t` |
| `OpenPareschi18` | open | `3fAjExDgwoxZsrxqwTQwzne2P4t9Bri5Qk73ZM35svJM` |
| `OpenPareschi18Explicit` | open | `HxVjwbkVrSGCHsY6Rx8L2U4wTo5UiYPJkxxWeqtAMnP` |
| `OpenPareschi18Normal` | open | `547Nj43iEBVMtr32wtyPGL7Jw9h3PG35sDMrcQPfQ3gC` |
| `OpenPareschi18NormalSpan` | open | `Aws1KPSorAXzPN8fTFwEvaQDxfj3dyzw8mUNd72w2cof` |
| `OpenPiecesUniversal` | open | `2uPyymwmFUsz5z1z8BGkVYExjBn4VJWpQcPS48uRBAC4` |
| `OpenPiecesWithTangentBounds` | open | `3c972KGpTE1VySg1g28ndac5TEEgih1hFStNPtKzGcQa` |
| `OpenProp314` | open | `2GhUzqMC9hYrUvetagiKXgpKKj2v67dcJbjHDcepjgjo` |
| `OpenProp315` | open | `82rLAicrKKYC1mQ9TKAZvS4myGAKfkh9BYPZww6q5bnj` |
| `OpenSardStep` | open | `31LR4hMeMFxaKuJj1r5tspU787iv7BQGEsn9cdBoLwmA` |
| `OpenSmoothGenerically` | open | `9NXxDvYSWqiafkzP5jPBjKLoGtbjX2ebhGaN8ESs6G2k` |
| `OpenTrivialExtends` | open | `3aQ3aGJTAwZJRkQc4yARSuhNmrzY1VXX138aQQhqAAoz` |
| `Sard.GrauertDualNumbers` | open | `47SNmd4qcukyRp5PLrkYKhumfXBSCsDBj8yTFBArirkf` |
| `Sard.H0EpsUpperBound` | open | `NRGma6nnADSw5TAYGbccfgP2pq6my17kViL7f235d5E` |
| `Bogo.bogomolovSemistable_of_bogomolov` | proved | `97w91EyKzcn6bCG9n862vWUVpjp1fRKDT28J78UgFpNG` |
| `Bogo.stableReflexiveReduction` | proved | `EXdNQrYEPUgwf46NfdkGmeyZDeTrKsLCfcC2nsdvErod` |
| `CanSeq.canonicalSequence_of_cokernelOnCurve` | proved | `9hEDskBfbgD5SmRrokJBL7SRVa9rkWQT8xQsgk6KXgMG` |
| `CanSeq.chi_cokernel_lmIota` | proved | `CWq8MdsABqYwqqoahxceDbDF1L662DM5uesLpe8udHf6` |
| `CanSeq.cokernelClassInv_of_pairing` | proved | `GKRrpCXv4dy59kcWchwebwDFMG6scYRHLFDKg3KxXLU7` |
| `CanSeq.cokernelClassInv_of_twistMap` | proved | `ATP2J6R12qkZkG6xdFfPE5nT9cqYxKrFQ7Knu5N8UMD1` |
| `CanSeq.cokernelOnCurve_of_class` | proved | `8ZpyXsqkSqran5Q4LdXF1ZKiDCWg3ReGzQ2XT3nCgyEX` |
| `CanSeq.cokernel_lmIota_mem_essImage` | proved | `8CPLd1wvZXdEuXZPDymHNcRRQaRD18KQkn535G26HXYw` |
| `CanSeq.essImage_of_germ` | proved | `7bQZxGFcvrVVZjSTkCpAraMkmgZQQ98HXe7ZjhWEy153` |
| `CanSeq.exists_cokernel_transpose` | proved | `7sVLw7VuBDS3BKGY84Tt98JASRM7cfhNj53WVd2Mi5PF` |
| `CanSeq.isInvertible_of_pushforward_iso_cokernel` | proved | `5mL7gX2xUePSwkmKxmPdYDj75yxus7xqUS25ZjpcDEYc` |
| `CanSeq.mono_lmIota` | proved | `4FCSsmcZ9q4L97rmRkewub7irPgvXuMMmooYUGSHbKjB` |
| `CharZeroBertini.forGeneral_smooth_of_charZero` | proved | `2NfN4yJ1egT2suMHPacafT41MJcJYV5HCbXKUpdco7nS` |
| `ChiEndCore.detCore` | proved | `F96EzrB3T4oWRsDnJZVtLFVNebn27maLFy6U5FCgiURu` |
| [Lemma 1.10 and the infinitesimal criterion](Results#l110) | proved | `EUBWFRXL34fdfWN3CznSnHbU7y6x41B7F1iMryaDU77X` |
| `EndCoh.endCohomology` | proved | `4Rk1uMmyJcmkujNG7mNkkUzWtgh3h5XWjEnxTxRz2Xk7` |
| `ExtMin.minimalExtensionStable` | proved | `27P34bDdHMqK1sRCgCx8UX15nzQGZoTpuYDJ9FbS77o8` |
| `ExtSplit.extSplitOff` | proved | `DVrhYETQkjM1UzKQFrYrGsGz7sCQCZEcZQXsFdSYZq5Y` |
| `GenericAlg.genericSmoothCurve_of_generates` | proved | `4yc9LzFxFnyTgQD4Lkczk6i1jvKa6duY9oLwLDCd55vE` |
| `InfBN.ENU.embeddedNormalUnique` | proved | `3fTiusk9tFhoURYWExHggienUU3gMVqNPsWUdZo3mqxb` |
| `InfBN.TPD.nTransAdd` | proved | `EmRnZm6rsrSwNsrVFF8iBe83ixQFCRC4i4w3dFJBLewG` |
| `InfBN.TPD.twoParamDecomp` | proved | `DcPLvBB3pRZEHZUwekxDUKQDrCZ8XXLuxMnprrruFNyD` |
| `InfBN.corollary19_of` | proved | `GqxPrG1nQJcGHrd4bXYmZ5BaX5TsUsyYTszpUFqgXRMP` |
| `InfBN.linearZero_flat` | proved | `GiqE7ipcqMdh9jgFQHjc6qBaMLp1QefjZkEpBmFM8evC` |
| `InfBN.nTransSMul` | proved | `8cXtkfc1yoM9U2vt1SqHbAoYdc6QeSkFWejZszj7fYpc` |
| `InfBN.normalIsCanonical` | proved | `5ffK6Ahu6Mqn2amAHczHNVqJRMH5sa9EyyLY1G3D3NNd` |
| `InfBN.nu_separates` | proved | `AXvFETbZ2t72LypUSkkhRzbicUpidpx2BSHhNEeH9zjh` |
| `InfBN.pareschi18For_of_explicit` | proved | `CsqS2U2eG6tGuxqivrpQa6o8DdL9WBqridnRpfBS17xD` |
| `InfBN.pareschi18_of_normal` | proved | `CZoUQVXPUCurQvwmG7kfhA9ijJ7561vcGTwS9het3h9K` |
| `InfBN.restrictionCodim` | proved | `FzztFnTQUBoSL6oD88x7Z9JpAyvEobNrq3DPKgd1AqAW` |
| `KL.dualTopTrivial` | proved | `FcRUi1UobMmk4NTgNCe7cgk4KZaiyiXwyZfg5tmBXMgx` |
| `KL.lerayEdgeLinear` | proved | `842jm15DEQdnAdtpTcj9dSAig4Te2R62MgFzyMgGnBQh` |
| `KL.mapsTo_commonZeroSet` | proved | `9fvr6Cg7CZSPnYtJRdA2L6Mms3YSXXuyP8o2RNBY74iN` |
| `KL.mumfordTopBaseChange` | proved | `3eTDphCNHptpDZSs5CrUWaAFb5BSQHiZX5oca8cXzy8p` |
| `KL.mumfordVanish_of_global` | proved | `8zmnT8MPBPQHKb6Euu6AdLMGib3aN7mBPWRunCKUx9YP` |
| `KL.phi_mul` | proved | `5sfZPZCRepBinWZawiDysuf8gFamoJFi6o9L8AHn3H3r` |
| `KL.shearChi` | proved | `9eKDM8G9TgM93VA5vsbkgQP5cSZRAQHqvDqLfRo17ntZ` |
| `KLVanish.hi_eq_zero` | proved | `2aBstudcndRwJM6ULD1kUvZ474wmUrx55JfpKXvfX5cN` |
| `Koszul.selfIntersection_eq_curve` | proved | `Du29uamBsjvjpXAdWUR7JkpRnbx1SrFt11nwSSrcxJb8` |
| `LMDualAlgebra.nonempty_ker_linearEquiv_of_surjective` | proved | `4KHRvmvC5Ysw3SEeS3sXoW2xkxBt3dCC1qJs3Kw9AkNa` |
| `LengthBoundProof.twoMembers_of` | proved | `4Nmuq6A7vRkm2X3UZ1Aig4pwkFmVDe5wE8YVAQ6fFAix` |
| `OpenBNStratumPoincare` | proved | `EXJq8MjBFUZF3afhbkMdzT7xahkyocWTWkfwwVKuRGE2` |
| `OpenBPFOpenOnStratum` | proved | `51M6AazU83jVyyJNz5oc6T8ETFp4biqETdUoYPzsDL4r` |
| `OpenBasePointsClosed` | proved | `sqi6N5j4zEoAUDrvSuZzHdmX1b8m6MKriDVzChrQNPq` |
| `OpenBogomolovSemistable` | proved | `HUqL5fQXrazqWaDEbMgaW1nMCJq7bDEqaVDXSUAuFJv4` |
| `OpenChiEndFormula` | proved | `6nFqTJzr633rSMNP1CYL1cpQv79PVT474F5vMmcYHf5R` |
| `OpenChiStructureZero` | proved | `5DFxa48LkbpYD33aDHJ9xDLwWp5rFqBo3vHZh9HpMXwC` |
| `OpenCurveCut` | proved | `AahA5nruk6DUd5sU1sBEVT4AJwjV65rap8cEuVjtCj4k` |
| `OpenDegreeDivisible` | proved | `ETWnFtJzczG3Lw16pQmfz2XQL16Nk9hSpBifxB6WdKM1` |
| `OpenDualPointOfNonReduced` | proved | `E6nFL53675xSSyWb5aq7Nmm2UgTQUae9i2SmFfMqDb8j` |
| `OpenExtensionStable` | proved | `2h8neUPkzUiumtdANS5iRdDMmViKM7QA6UXfMM92WXVJ` |
| `OpenFlatInTrivial` | proved | `DjC6ytQuwvEs6CAji8ZThQH79cyvtD53SGKGNhif2Qsq` |
| `OpenH1StructureTwo` | proved | `8rstBkfRZF56x7EaijckA4HAt23MgD1B5Gf9havGpuPX` |
| `OpenHomCount` | proved | `54E5yoXkQX7b2kBbJHHkHHvMaASfSAXH3tLt1K1gJZ9Y` |
| `OpenImageOnCurve` | proved | `BvEyNF3GVdTVrLfanXaFdZVV2ZUY5zRAiDj3KkgurHZE` |
| `OpenKLChiProduct` | proved | `G4f6EEMCcao5JZxKPpWN2VpQ5gJvLkAP2o7EACyPrsfH` |
| `OpenKLStalkReduced` | proved | `v2BCNmTM3JZu5Ca63zehVxNXHW5RHypz2TmQ5LcSDNe` |
| `OpenLMGeneration` | proved | `35KzbdJxz9S1h8eLi778QWiivsqYcdh6YTBPyytZsM7s` |
| `OpenLMStability` | proved | `2PiLquc8oTsRixXtfkjjEKzjKsM4HNLiGyjrWTa3YhVE` |
| `OpenLineBundleH0` | proved | `23G79ggzU6KsS2cLT6qyJwn1VFA17LNgrVUFbkxKVi3i` |
| `OpenLocalLengthOne` | proved | `8rw6mqjPo2MjRBamXg6PwaSH5Xb8CSPPr4NPQ3b5vfR8` |
| `OpenPareschi18Split` | proved | `9ezQq85SPTgUxXWLAuZWrFtDSP4chu9kHKibJQWQunm9` |
| `OpenPareschi18Vanishing` | proved | `BTBV5vofPHCeuHsqE82rmWU84YTr7cLvN6FACh2RgBan` |
| `OpenPetriClosedOnStratum` | proved | `C24oJV8JcSBGFXV3rgoQTn9u7puUhHffcp43w5Q9ar37` |
| `OpenTwistFamily` | proved | `9gyBrf7XaJt1bmrZTjFtcSkRxLihEgWzTu9DMvkULWZi` |
| `OpenUniversalCurveBaseChange` | proved | `egD4eTKBvYHvrLut3yUW2kgYYJfCtxkAxtZMQC3BF8d` |
| `OpenZeroDimLength` | proved | `GuLeo9ZjsRumPQcibG5yfGBmEKWX4rTZS8ggvMWaN38S` |
| `P315.homIsOne_of_canonicalSequence` | proved | `AGQGMBwpQrei9Ydv4Xecxc9yd4xbsMJYfQauSLnc4w98` |
| `P315.prop315_of_canonicalSequence` | proved | `pZB3dmM7vFcJ5BycXDHMKCQ6tVyvMFPi1Qy25vcfoN2` |
| `Sard.CutG.fibreNV_locally_open` | proved | `6pjcyusfXBoiYQtMPGopRLDZGYmjBZGF9RimBNE4q7j8` |
| `Sard.DegreeBound` | proved | `5WczScWj8gXfgP1NPTCWW9r796yUWx4cAUJUxgitTvDB` |
| `Sard.EpsSequence` | proved | `GfVvmCdFLYuwWEzCjAryBM3ZjKQjRYkyuTL8x3wvexcR` |
| `Sard.ExistsSmoothPiece` | proved | `BNo4ZvxTEUSxCCcjTw21BbXDirSHnVNLz4EzyWd1Mt1g` |
| `Sard.H0TwoTermComplex` | proved | `9cLxLNwYwxhmN1Q55WbAfps3JiBttBLxagg2D6ct2sfD` |
| `Sard.KernelMul.kernelMulModelHolds'` | proved | `8X6NhAqyibTR2phX1tGVkF8Y763k1vzGLz8Co7H8RxUE` |
| `Sard.SameZeroSchemeUnit` | proved | `J3AeRqCswk9nJ45BFafbctV5rVjGBRJHVwyuSyzGzA4g` |
| `Sard.TrivialH0` | proved | `AQ7B1Pvqu49Ajqa5ZE2jL57G5x5wUH9Du4fmdXVAMJVj` |
| `Sard.ZeroSchemeClosedFibre` | proved | `XmqUDNLsR4L3FB4UpDTSKeoeBehTE9Y8mkkMJ4sFEfm` |
| `Sard.corollary19_of_decomposed` | conditional on 1 open points | `BihcXSPfhdYpkpSQPBeDiZNnSHoHxRkrcsqwC255aVNK` |
| `Sard.epsSequence` | proved | `8zoAt1kGWhPAo99HQKYCDAic8npVXwKHobRV4zENQCuC` |
| `Sard.existsBNPieces_of` | proved | `HiESWVqjYzeMi7s1T6pskpzcHQRSEaTRwe4CfdvnkedX` |
| `Sard.fibreH0EqH0` | proved | `7mJGCtm2zKVz6FyM1UkG4ic3QYNYiEx28neEy6b5juEs` |
| [Lemma 1.10 and the infinitesimal criterion](Results#l110) | proved | `97vuBTuhpmgSeUoCJFZNL2gu1XFxLggHNJq11uZZp5ob` |
| `Sard.h0TwoTermComplex_of` | proved | `6pDxc7As6ZcU2dtg96Fch1gEJjqJGFR8uRGhHu4iSW2v` |
| `Sard.isBasePointFree_iff_generated` | proved | `4BNFVDBnvAqgs8eWJT7zLSebiSTif5hE1ZnVdAMbLcN6` |
| `Sard.isBasePointFree_iff_nonvanishing` | proved | `B6KyJwwm9u8H9uaVPNuGx1U2b836uoQepwJxG1hr3Cy1` |
| `Sard.kernelDimDualNumbers` | proved | `922tJrheFkb9xovJ7LGv44QynqWMKkCFrmZ887ccvhFs` |
| `Sard.liftAtSmoothPoint` | proved | `Ci7FYZtavUsDPZt4fbe2x6VnsBj8M9Sy4UQb7tRWhdKY` |
| `Sard.sameZeroSchemeUnit` | proved | `CQ5qEuugrymb9a2mgnRRfUkFQzPqxmDK9HWwvFGE2V4T` |
| `Sard.sectionsDualBaseChange` | proved | `2d5Kcxnb9z6RK6PMrCA5iG1nS4MpzxaVHLY2tnomwxMB` |
| `Sard.trivialExtends_of` | conditional on 1 open points | `7VNQ928VL1ab8ZkGB2cRSUHEFE73T5R2XiWVdQvVZMjN` |
| `Sard.zeroSchemeClosedFibre` | proved | `A2RXvsWiYTiNXZGS9rDLXDdYeG9B9uNkpXMh5SzAjtB1` |
| `SimpleBertini.forGeneral_smooth_of_simpleBasePoints` | proved | `FPNPUK2Dc5bS8D2PqoTLq18ApJmL4wp7tCwovY2B2BRc` |
| `TwistProof.translationTwist` | proved | `6ympME8ACeCwAPJYdTy3guD1Q7cxQwZ6ogtAQAapJvtY` |
| [Adjunction](Results#r-adj) | proved | `9t7yZFvAcmunX4RiuLTgUtwQtXCkxAZTyEZHaXTfbyTT` |
| [Bertini in characteristic 0 and the base locus](Results#bert) | proved | `swcR8F2QTQy5gzgVnE85uB4ZZCehBdSHHcoU5cMsyJ7` |
| `basePointRemoval` | proved | `CjTHWFgHC7BfdG5ZPehQGKM5sWYDn2ZCZeEMrT1qQRd6` |
| `bertiniInput_of` | proved | `HfXe1oMgvckmbyz3kJ2cQVYCAaZUWijduGkFGF2Gyu52` |
| [Bogomolov's inequality](Results#bog) | proved | `9aBnqhakhPvqNLecmg5LkUHECzSKM3tjtqf3R95SEYC8` |
| [Bogomolov for stable sheaves](The-argument#bogomolov) | proved | `2wNyA595r4rwrHW69DQPWGEy3wYkhJzjUBJ5GAEdD5Yu` |
| `canonicalMap_of_quotient` | proved | `7iE4YpijRbcVEyaqdhkUg8VeYCEUn8hEPTUcwUoWge43` |
| [Riemann–Roch for $`\mathrm{End}\,F`$](Results#chiend) | proved | `2hsGBJE3xCzKKo3HcWtZqU8Bb3VbPJBjk6cpE96ek43p` |
| [The Euler characteristic of the structure sheaf](Results#chi) | proved | `FXmCttEyPU18Eux4KoVtAjMJgJduhEFp5KgKPpqFuJjp` |
| [The Euler characteristic of the structure sheaf](Results#r-chi) | proved | `GEQMAMY9Wt5pTyY7kaTjVx7fiePspCidn3qZ8aQs1WDN` |
| [Serre duality for vector bundles](Results#r-bundle) | proved | `2a11gM9mjVHAaVfeg3nzZ2RGyRn2CaCPCRT8RexNFJpu` |
| [χ(L) = h⁰(L)](Results#r-chih0) | proved | `5X3L2N9JPSe5tkM7ChPRJjv58tQTqjWyx1DzL3La72xn` |
| `chi_lmE` | proved | `6qjdHDvFukox6wDG8dyfdAkBE6i7VSv4NBahjoj1BdBH` |
| [The Euler characteristic of the structure sheaf](Results#r-chi) | proved | `Cbo3VkGBsAH4WL3ioJr1KGF175jFGTSTrUYv33LiJwaG` |
| [Degree on the curve](Results#r-curvedeg) | proved | `8mR4oc7HmNmstXBqqNZJDXfGPi21NMD2etJFCP7d9Jx2` |
| [Quotients on the curve](Results#r-quot) | proved | `GL6VxLjMMYdtrpKPz7xALjvaVieW1pah1qj1CgRuRzvq` |
| [The invariants of $`E`$ (Prop. 2.1)](Results#lminv) | proved | `EWsz8HGpisGU6xnjrmoQW14qNE8b8EZ5t6YRniDHSHqt` |
| `degreeBound_proved` | proved | `EUSdyCyjsR2PfG7kmHdWPffBB25MGqkWRuFX77vYYffD` |
| [Degrees are divisible](Results#div) | proved | `Fcf4d1JawyRU6nnWPrQSCwbVmcrh13FJBcz11hTBMhqV` |
| `divisorClass_canonical_eq_restriction` | proved | `3bKoG975ZMdo7vuEWr9A22e34hgFR8g5Umy5eLMooQct` |
| [Elementary modification](The-argument#elem) | proved | `DXMqWJxNApFQM3DJpMf7snngS6YTY6bmT6pEuJhmgEA2` |
| `existsSmoothPiece_proved` | proved | `EzVZXFD7b9u7Aok4R5XKrP9kNXQCKrEeoeJGYbFfjJKx` |
| [The evaluation map is onto](Results#r-evalepi) | proved | `9ngBvz4L2Wd1ou3YAs2oGC26jBXSirVdacFhhBNnhCbR` |
| `exists_isCanonicalDivisor` | proved | `E5uDHBQTfz8DUtWxYpipd41caEV4e2pM2AQaC4edzbYv` |
| [A base-point-free divisor generates its line bundle](Results#r-gen) | proved | `BiLR47D7Bgh8r7myL4UkEaQTsmzSH42icKEcH4HjpMvN` |
| [Prop. 3.15: stable extensions](Results#ext) | proved | `3ozscbrSLYQ1qkwyzmGLXCw1Lg6PbGUzZwnTWc59M2QU` |
| `finrank_cohomology_eq_zero_of_pos` | proved | `Hr6mW5p4Wh3GqU53tH9vgL1dNb63L8n8ZvnWxJBKZ6d2` |
| [The Euler characteristic of the structure sheaf](Results#chi) | proved | `4pEBoVug4C1WeSCiw2LWxQUfS9LAiDcc5bqWK3o7dS8a` |
| [Serre duality for vector bundles](Results#r-bundle) | proved | `FJ7PgLCkYkXdT8crTigZyT463zwPqwa4earMDg6EuLQm` |
| [Counting homomorphisms (§3)](Results#count) | proved | `Hxitejr8u3AubVdx6JaXuPsL3Aq5ggwN5FnfwiejN8bc` |
| [Flat subsheaves of trivial sheaves](Results#flat) | proved | `HNzo1JWKpXXFfvUj6tqTZShZzrKbpJ3ba3iWq5U9w2gU` |
| [The base case on the generic curve](The-argument#genericpetri) | proved | `CWjaJptAwEiB8rtkprj6UhdshyfPTq96Wyu8avH2bPwC` |
| `h0TwoTermComplex` | proved | `2Bkbp63Cy27kay8unPaa8iCqPymnj2u23ordMszMtFB8` |
| `h0_sub_h0_canonical` | proved | `CzuNETftuVnffXXKQasWJTebcxdAVUwtN9FzK8AwvMEM` |
| `h1StructureTwo` | proved | `DJUKHdApFzodEcA3xCHFfCUNynSZpLUcwUgkBXq9vFTX` |
| [Flat subsheaves of trivial sheaves](Results#flat) | proved | `F6nD3rUdEN69fqLG9ayX26dPFXCSBMqEWpD5yE6v1dcw` |
| [The Euler characteristic of the structure sheaf](Results#r-chi) | proved | `HqohFgthu2NcSn8MXjsn5HYUFNCccKKn8ftkKBYas7U6` |
| [Counting homomorphisms (§3)](Results#count) | proved | `G8YhWpL5mPPYQTqxjypDnwMHEQXoLG9qiXSBvABVUXSU` |
| [Homomorphisms from homogeneous kernels](The-argument#homkernels) | proved | `6t89ufM7tho5u6JizMqUvfvQjSkWkAPsi6MnjgnRZJ86` |
| [One homomorphism to the curve](The-argument#homone) | proved | `4VQ3xsCHeCz5SWZ5V8W7JQpPRPrGQsrM9QeZDhvgcJxk` |
| [The image on the curve (Prop. 3.1)](Results#image) | proved | `Djaj7EsQU7G9pXZXFA1ApWoFySthDnHYbLQtDKEHhEpD` |
| [Lemma 1.10 and the infinitesimal criterion](Results#l110) | proved | `2y1svKLGGfcTvSBJG7iVgoM7qTAe6Jh4foCZmHxSzvZB` |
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
| [the Petri property](Home#main) | proved | `56xtt1MELewNkQNc4A1qUUDQX8chaVCk7YMjdW6Pokq5` |
| `mainTheoremFull` | proved | `yh3JAXFWQLDWU2R5yuQYmjR1f2HHdoeRgvzFtD1Jt1Z` |
| `mainTheoremFull_of_mainTheorem` | proved | `3wVt7sxBceyhxdUL8Rx7NurXkuu5Vpg74LbSYwAkDebF` |
| `mainTheoremFull_of_openPoints` | conditional on 2 open points | `96YGXh8kNfx5hchgR3gLk69NJ98TY789J7nMWRwJ7KWL` |
| `mainTheoremFull_of_petriClosed` | conditional on 1 open points | `97Fzy37RhdHEnrUEjybhstq4pptMPrCq8PzZixabvw6S` |
| `mainTheorem_of_38` | proved | `D85BWiYfoQvQVq22xh9A1NYzNwFEjtrA7XoLrUkXNKm6` |
| `mainTheorem_of_39` | proved | `BnKwrarRK5Q2M97YLmnapHXQb6LBTsGwrhtt6tihVRiP` |
| `mainTheorem_of_40` | proved | `6Y88aYuFUvTeCuVGPVawFFG5t9xUtfkqi2FVQiVRYJaV` |
| `mainTheorem_of_41` | proved | `N4TMyzMhs27UUXQYyqxfCN3bUFH57VnN1hitLQpDfbf` |
| `mainTheorem_of_42` | proved | `DyTiKyiHEQq2Vtv7LSpN1PtdFkbLr1f1NrrT4GYmZcgK` |
| `mainTheorem_of_43` | proved | `D3VUAxUsF7Cz1fAw7R7xqb9yFF79WD1TYR6besJzGLW8` |
| `mainTheorem_of_44` | proved | `3TwZzq7izJXCLnTJfGZeL4bwspE8esaXUtJSso3yadVf` |
| `mainTheorem_of_45` | proved | `8KCZcjeYaamauQKDoixdqdjVHBuoNNzCbxo97wQNMEgA` |
| `mainTheorem_of_46` | proved | `GvDctJpbNjQqiDzNGYuwZwNjYxdm9SxjMrEDmz6ugcWB` |
| `mainTheorem_of_47` | proved | `ENZpTEeMGCqdRr4dt4G6wW5LxgyC58rWxyCkEMHLkgS4` |
| `mainTheorem_of_48` | proved | `HXhZm2UJ5tdEMx9aR58Fgro1AAzWMGv9gWnba3sM6enS` |
| `mainTheorem_of_49` | proved | `FV4YZ7mdg3rStUcFY1ozSaxLuBtMaN6oPkC1zU5uhR9` |
| `mainTheorem_of_50` | proved | `DgZkX8TKbcALoweBbWwfuWEyvPKW2q1EAxZyV2VGnXkQ` |
| `mainTheorem_of_51` | proved | `9PT7XG6CMEwgAUfDQBRy3TUPzmHonsCrkYK9TJ9raTpc` |
| `mainTheorem_of_52` | proved | `CSP3YxQqcy3Gjzp4jxcVGKsbm6sRpV3dY1stU4NtyQ8W` |
| `mainTheorem_of_53` | proved | `9MK7oVKznknY38DEQWf8mFBQhcfeQY7iLuLx7CSzPTfL` |
| `mainTheorem_of_54` | proved | `41jNqprbwo8X86yiVc9zjwoUQTMwX8sCQtmw68Hfxh8X` |
| `mainTheorem_of_55` | proved | `J1WxKym5J5FSd4Z37fdFXjZ3mmoQbHzNE38PQGYRTtNW` |
| `mainTheorem_of_56` | conditional on 1 open points | `CYgD4aPKnj9omQNcfEWCGgkNMpRfoayNRfFVrX9ZMb8e` |
| `mainTheorem_of_57` | conditional on 1 open points | `89G1X7L3HAym29gLAGHQpGbdeNmqXKR4oLaBUDmCXacV` |
| `mainTheorem_of_58` | conditional on 1 open points | `EPpp57B4MAret1oViA86egp5LmgythUgpG9sJEZYN95t` |
| `mainTheorem_of_59` | conditional on 2 open points | `D9oxRdsfPCMjWBhgqFqB5NGmDUzFe7WcqsGaRzwuPGH5` |
| `mainTheorem_of_60` | conditional on 2 open points | `C9rctAq1gRpSPH6GR4i7Wst72QbYyXnZ7pzZuy76A3Ek` |
| `mainTheorem_of_61` | conditional on 2 open points | `85niyiRJy4cS7AU2R1XrrMQyHH8GtyAYE4ARe72WRRoP` |
| `mainTheorem_of_62` | conditional on 1 open points | `Ekm7zXQsro8Rd43yCSacWsbk9yfAU4gqNZgB7cdgSQWP` |
| `mainTheorem_of_63` | conditional on 1 open points | `41mJUzZcxDgRCLgHiomZHbBrpWFEFUHxdTdGArRhotEj` |
| `mainTheorem_of_64` | conditional on 1 open points | `5KY4FbYFdk8orSLcMEa4BtAdsVCsMzgfkGbyQsCAShm8` |
| `mainTheorem_of_openPoints` | conditional on 2 open points | `GxiEpQM5piuG4jHYP1DQwHT9X9FUsz6bBkjdZu1U5q2q` |
| `mainTheorem_of_openPoints_dualPetriVan` | conditional on 3 open points | `2x6wva7P9HN7WV2bJo3yjV2ijXmEeWt529fAqk4fF2vD` |
| `mainTheorem_of_openPoints_klStalk` | conditional on 3 open points | `AZp8mctTh7VV7jwH46V59wetRAD7vfdVWLJ5dWRz6Kvn` |
| `mainTheorem_of_openPoints_split` | conditional on 3 open points | `36PAQTcafirzDtaufoNyyKy1GwBeSTvP68FDzkWGYJom` |
| `mainTheorem_of_openPoints_strata` | conditional on 3 open points | `E5NmzfrEWZWWFaAEkYT9xzphhZfWh4rN4rXrx1Zb3qfo` |
| `mainTheorem_of_petriClosed` | conditional on 1 open points | `3XxWTS7jo5djeUwvNjgG29df8o7TJMYmboCitnrR7fCF` |
| [Injective endomorphisms](Results#r-monoend) | proved | `5F7mkdKhmPS868NCS6fkFyFXXRKBKe9VfUmoyLovqVJe` |
| [The zero section is not a curve](Notes-on-the-thesis#zero) | proved | `5vj85smGtFxCdfoxvNGvQQEuHApZDXLa5r4HCEDEzxZR` |
| [Brill–Noether strata over $`L`$ (reduced)](Named-statements#strata) | proved | `AEj5HUtYDgnGcx1kC3c9kqM79w3RziZnYDwTE6sqSoPj` |
| `openBNStratumPoincare_of_petri` | conditional on 1 open points | `7qdpgh6QNuPmWgnpXnXs8QcU9LsNh9ydkUdjaszKH8Wf` |
| `openBNStratumPoincare_of_split` | conditional on 2 open points | `3MkigfUU6HJfh6ARNqm4HrEajPyV2gpQw9R1NJdR38iZ` |
| [The Brill–Noether strata over $`L`$](Results#sard) | proved | `DgZ1quYaRKezpVsVuHJefJgN8rZYrA6ucx74TqMNfLBg` |
| `openBasePointsClosed` | proved | `6b8eUxMBZXQ1nNK93EaHk61WRqMxTQtqy6pp2t7hjsbM` |
| `openBogomolovSemistable` | proved | `G3NppNFGVytXPUuJ19PUGjJJEHbv5joAL5p121AWjoMV` |
| `openBogomolovSemistable_of` | conditional on 1 open points | `58BUGiHic2jPP27ApJrtXU7i6mEdS9XA2h3hP74HJ9Lm` |
| `openChiEndFormula` | proved | `9zp1tPYhsducnzCVtEcXgMuvSdKEotwJ3qHnFoZqvBqt` |
| `openChiStructureZero` | proved | `F8RDLWmM8Kior6eH2y7bajxsCWEFCGvUyweDBonCBnfW` |
| `openChiStructureZero_of_h1` | conditional on 1 open points | `C2SEGbunhzN7XmeKrgthrQRb2t6wAJg3P1QWPehQybxn` |
| `openCurveCut` | proved | `H15twD4wCHhB7V518pz2uYpiztq1BNWwVVTFpofnodvG` |
| `openDegreeDivisible` | proved | `3uZo2YrrEVy4oksmw8fmBzbf7LiyrWAJXGWGj35nsTr3` |
| [The group $`K(L)`$](Results#kl) | proved | `FFGxj5SM91x1fyHyqsYnjvj9Q2HzzWPDFEoBK6tMQb7y` |
| `openExtensionStable` | proved | `D2Xk7TjUyrGphoCiFifJzDwsbtqezkD3SnQ3qfiZc3xz` |
| `openFlatInTrivial` | proved | `BecntmxCqYSfJhqkM6f5UXVrfUGEcmvHopERuCCkSvFa` |
| `openH1StructureTwo` | proved | `HHiWHR3DmTSPjqDyVvVrgmVyzVuFUHwoo3XQt35QUeSu` |
| `openHomCount` | proved | `6YTUeHDPxFUyeJxvCjc6FZ2ZDdVT14qDDBg6CeYoHZY9` |
| `openImageOnCurve` | proved | `9zLZNp3fpRwmyNvGpp1yrfd38HngngyTw92oitCycDHw` |
| `openKLChiKernelLe_of_bc` | proved | `4La58bGkDX9ByvAWBQ29wi4QGgCExoXjvriwi9jN6hXZ` |
| `openKLChiKernelLe_of_finite` | proved | `HWfxuvLFCWqGMVUpHFr6SomjvrkSYuDzKpa76o7rWzJ9` |
| `openKLChiKernelLe_of_global` | proved | `8NUPSGvBrc6ogPP1zGoXv7JoxDTXNcTdWoajgYjYu7ZY` |
| `openKLChiKernelLe_of_mumford` | proved | `9YzVVUjgeHjLSTvjjesd8sATEFSbTLHCmidfXPpaDGDz` |
| `openKLChiKernelLe_of_reduced` | conditional on 1 open points | `CVwinmGJ1ACPMdrmrwQkACgEEBZHiCrM9ZbxsQatNkze` |
| `openKLChiKernelLe_of_seesaw` | conditional on 1 open points | `FEFeyxYi4PxyPdUYEd7bXEWGQ44W1sdpcfLhvNWjVW1Q` |
| `openKLChiProduct` | proved | `7b6HzFV7vmMkq24DbvfEGD1LPPJBEeRXh1JntxUyv5aU` |
| [The group $`K(L)`$](Results#kl) | proved | `Kego2HaYS33b76j6Z5MNbfWQV1T17BnLKKbXoiZ3db2` |
| [The group $`K(L)`$](Results#kl) | proved | `AhrpFWt3qneF7BBN9n8MQA5ndNYTACYBCPoZfFZwLG8i` |
| [The group $`K(L)`$](Results#kl) | proved | `9UriLNHJTWwX8Na4pjY4qBRZvhVi234uYogSsv6G9qwA` |
| `openKLGlobalVanishM` | proved | `7Wp3BcuFHn2BVTxRdqc7dDQe6qNHGT7uydgjVQKMrj2j` |
| `openKLMumfordBaseChange` | proved | `9pKTodpzrDM6RQwXt4xWNSU3icjpi3audHDwJLuhwq8C` |
| `openKLOrderChiLower_of_edge'` | proved | `2iQdxz5f1rpxTniuk7pbffZQ1ruU5zCjhomCkDxNVR2z` |
| [The group $`K(L)`$](Results#kl) | proved | `B4bd6neTnxatCtNpgAo8WcbtW37NN9KXT2xsnhXDYQ1J` |
| [The group $`K(L)`$](Results#kl) | conditional on 1 open points | `FxJz5RgGAgibKZbCF7EBb1bjvYW1iHvPzZMozM58DKRN` |
| `openLMGeneration` | proved | `m6UQ9BhQEsiGWpTRSxRAn9kxTubdLwbSxMUTYad5o5F` |
| `openLMStability` | proved | `F94SGQeu18iUXqusnyfgjsYp6gojXDVMnpeLrtWVv5qL` |
| `openLMStability_of` | conditional on 2 open points | `FVZT1p5hEhFQJnUB1cp22jrfaDbP9rKoJr2rkXZPnrbj` |
| `openLMStableE_of` | conditional on 1 open points | `5URGNACLy34Z4jy1kRaKb1zPU2V8cgrwWL12TYTDDo7i` |
| `openLineBundleDivisorInvariant` | proved | `cQCDyYb3h8D7DaRz1cQJ79176XkRDou2bcbAJ4528vV` |
| `openLineBundleH0` | proved | `9QAeby6Ed3ZPj6Ahny9W6DwkpaPTBc7bVRWwZusH7qom` |
| `openLocalLengthOne` | proved | `oqHvZhvTDH3ZCxV1uqYfRZtkH7A1rAYCd36ztMYGND3` |
| [Prop. 1.8 [Pareschi]](Results#par18) | proved | `3oEFY1E17aQkem5HzMw7TvjtuAvdVqPMfos6tRi2Ruug` |
| `openPareschi18Split_of_decomp` | proved | `Dv6xqwaEHskc2Mwtz2buJq1fdFaMCgtZWN7nrStjFtt5` |
| `openPareschi18Split_of_vanishing` | conditional on 1 open points | `By5Nv2RFXXyKiR5f9XS8ajsvafnFm541Ji2zmDD2DJM6` |
| [Prop. 1.8 [Pareschi]](Results#par18) | proved | `7dvwNotjczT1gDeLnzxeZwgo5Nc86gJK768NBEd4c3v9` |
| [The Brill–Noether strata over $`L`$](Results#sard) | proved | `5NvLJNPZEu783q5mmb4yKVcxqBpmg43AWx5jbXzHxBnA` |
| [The Brill–Noether strata over $`L`$](Results#sard) | proved | `6osKdUf3yZWQ16zyawFX5iUQfKE2ihZ6WwUC5ZMxwtJE` |
| [The Brill–Noether strata over $`L`$](Results#sard) | proved | `5xkTtUbLPYXL8mnZBcoBBDvAYhiS6ZUC38TMfrjWFDNq` |
| [The group $`K(L)`$](Results#kl) | proved | `49at9FkL4hrStWKP5J9kKfmc8UssNa8BnF6LF6nY2Aj5` |
| `openTwistFamily` | proved | `CNiRg6rYWoDFuxL7yprxi6TZUSKba2hieUtyuBVxX6Bw` |
| `openUniversalCurveBaseChange` | proved | `GVtXD7xyu7T7igKKqyRxwTHZVL79NXPpZaP4YnrLJGzE` |
| `openZeroDimLength` | proved | `GQNNg8g6s3gfsADpfAvEjXjg9Hu48HZwuzByEzUhUUoi` |
| [Part 1, Cor. 2.2](The-argument#part1) | proved | `CpVJQiphfzPFoMS15PAwrTVrvPABHk7X4ePfZzmCYbCx` |
| [Part 2, Prop. 3.2](The-argument#part2) | proved | `EM2Cjvs2hYxke9ouzjeLzDMx3rvFB5YsqrsQqeRGFaEN` |
| [Reduction to the base case](Results#r-basecase) | proved | `DUf8Y7cbEDFBTsxP7DeQQqQhmtFMtbzvSVGg5QhNHKZk` |
| [Prop. 3.1](The-argument#prop31) | proved | `XbqmyLStZyL9E2cH3ZnjZQFxNmLAH2eWx3X7cehRk5k` |
| [Prop. 3.3](The-argument#prop33) | proved | `4K4ewRtvkZktSgMwz7juW2yEq5xdyRZmckHrokSpQxut` |
| `rho_nonneg_of_petri` | proved | `5MLMtJsRpVQ9zYECQ8Ec3QXUcLt7dyDQLjkCDkFWfAZQ` |
| `rk_dual` | proved | `87AUUZxR53E5DWfBFDWFKfTXLkeTzdnHWKouVRXkD4KM` |
| `rk_dualSheaf_of_isCoherent` | proved | `hZCrcTgTduxH4o6Tqg7DzdNM9t5cufo4eBVw41UdBKo` |
| `rrSpaceFinite` | proved | `9cKM9U4ffL6e6XVFc72JLfwTcf5YXUwgmAkBDwF1QWX2` |
| [The group $`K(L)`$](Results#kl) | proved | `53J28sDoRjJGQc4FhUtoB4FK1ycKLt6Ns1ySmomLD6E` |
| [Stable sheaves are simple](Results#r-simple) | proved | `Fq4q2unhdk5g95CQAZbD8s3a7y45uffJDfCEE9bGvVmx` |
| [Torsion sheaves have non-negative degree](Results#r-torsion) | proved | `CAnEseQBxiS9FpN2VG9ALEQgTFseagNrd4ao5by2pYHW` |
| `trivialH0_proved` | proved | `EjQoH4tv926RmnhqSdjcb7YzPHFKiV5dXJmEDPEryeC7` |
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
| [the Petri property](Home#main) | definition | `GVr72fsMAoYU33ezD1T7BEtfxoSdQp5mvV2RhUcUdSNB` |
| `MainTheoremFull` | definition | `EKitgjv7CKRpM7vcTkTLgWurBgQKpD83GVanV5jbD6F7` |
| [Injective endomorphisms](Results#r-monoend) | definition | `HB69xmkP1QcNRUHrQr2gMTKbE76f7CV4frp6MYJvJjE6` |
| [Stable sheaves are simple](Results#r-simple) | definition | `C1p8qNSUM9JZzbMfVUYhGjVLsJMYripXPrmQsyLnaTJa` |
| [Torsion sheaves have non-negative degree](Results#r-torsion) | definition | `C1p8qNSUM9JZzbMfVUYhGjVLsJMYripXPrmQsyLnaTJa` |
| [Trivial sheaves are semistable](Results#r-trivial) | definition | `C1p8qNSUM9JZzbMfVUYhGjVLsJMYripXPrmQsyLnaTJa` |
| [Counting homomorphisms (§3)](Results#count) | definition | `HzfrwGYzeNJPyMe9UDUQwKvhgUw54mYGuoghAym5m7Fy` |

---
*Generated from [AbelianPetri@75aceb58](https://github.com/marcellop71/AbelianPetri/tree/75aceb58f4ad06dfdc318042230a5ee0aaaa3122) by `wiki/build.py`. Do not edit here: edit `wiki/pages/` in the repository.*
