# Module verification

**Full suite** · [Verified](../verification/20261217T132016.102233Z/result.json) · [Lake log](../verification/20261217T132016.102233Z/lake.log)

Run `./modules.ps1 status` for a fresh comparison. [Module guide](modules.md) · [Open research](research-frontiers.md)

The **Uses** column follows Lean imports to the nearest numbered submodules. A T row checks the combined interface and runs the linked independent scripts. Each evidence record points to the exact source fingerprints and build command.

## M01 · [Unit fractions and prime reduction](../lean/ErdosStraus/Modules/Foundations.lean)

| Check | Acceptance | Uses | Build targets or scripts | Last evidence |
| --- | --- | --- | --- | --- |
| M01.1 | Exact lengths, splitting and scaling | — | [Basic](../lean/ErdosStraus/Basic.lean) · [Reductions](../lean/ErdosStraus/Reductions.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M01.2 | Constructive witnesses and prime reduction | M01.1 | [Construction](../lean/ErdosStraus/Construction.lean) · [GeneralChildren](../lean/ErdosStraus/GeneralChildren.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M01.3 | The six possible residue classes for four | M01.1, M01.2 | [Mordell](../lean/ErdosStraus/Mordell.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M01.T | Scale the two witnesses at 538561 by every positive integer | M01.1, M01.2, M01.3 | [Foundations](../lean/ErdosStraus/Modules/Foundations.lean) · [verify-erdos-straus-28-mod209](../shifts/verify-erdos-straus-28-mod209.py) | [Verified](../verification/20261217T132016.102233Z/result.json) |

## M02 · [Residue certificates and finite bounds](../lean/ErdosStraus/Modules/Certificates.lean)

| Check | Acceptance | Uses | Build targets or scripts | Last evidence |
| --- | --- | --- | --- | --- |
| M02.1 | Soundness of integer and polynomial certificates | M01.1 | [Certificate](../lean/ErdosStraus/Certificate.lean) · [PolynomialCertificate](../lean/ErdosStraus/PolynomialCertificate.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M02.2 | Numerator five through the prime 997 | M01.3, M02.1 | [Five997](../lean/ErdosStraus/Five997.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M02.3 | Numerator six through the prime 4999 | M01.3, M02.1 | [Six4999](../lean/ErdosStraus/Six4999.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M02.4 | The remaining prime obligation | M01.2, M02.2, M02.3 | [Checkpoint](../lean/ErdosStraus/Checkpoint.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M02.T | Recover both targets from the surviving primes | M02.1, M02.2, M02.3, M02.4 | [Certificates](../lean/ErdosStraus/Modules/Certificates.lean) · [verify-five-unit-fraction-power-paths](../structure/verify-five-unit-fraction-power-paths.py) | [Verified](../verification/20261217T132016.102233Z/result.json) |

## M03 · [Denominator ratios and geometric progressions](../lean/ErdosStraus/Modules/Geometry.lean)

| Check | Acceptance | Uses | Build targets or scripts | Last evidence |
| --- | --- | --- | --- | --- |
| M03.1 | Normalize denominators and transfer marked divisors | M01.1 | [CommonQuartet](../lean/ErdosStraus/CommonQuartet.lean) · [MarkedTransfer](../lean/ErdosStraus/MarkedTransfer.lean) · [Paths](../lean/ErdosStraus/Paths.lean) · [RatioDual](../lean/ErdosStraus/RatioDual.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M03.2 | Classify integral and rational bases | M01.1, M03.1 | [PrimeSupport](../lean/ErdosStraus/PrimeSupport.lean) · [GeometricFivePointwise](../lean/ErdosStraus/GeometricFivePointwise.lean) · [GeometricSix](../lean/ErdosStraus/GeometricSix.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M03.3 | Separate one generator from two | M01.1 | [GeometricExamples](../lean/ErdosStraus/GeometricExamples.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M03.4 | Force large ratios in families of solutions | M01.1, M01.2, M03.1 | [RichProgressions](../lean/ErdosStraus/RichProgressions.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M03.T | Check the ratio obstruction at 538561 alongside existence | M03.1, M03.2, M03.3, M03.4 | [Geometry](../lean/ErdosStraus/Modules/Geometry.lean) · [verify-five-three-marked-normalization](../structure/verify-five-three-marked-normalization.py) | [Verified](../verification/20261217T132016.102233Z/result.json) |

## M04 · [Shift and divisor tests for residual primes](../lean/ErdosStraus/Modules/PrimeFrontier.lean)

| Check | Acceptance | Uses | Build targets or scripts | Last evidence |
| --- | --- | --- | --- | --- |
| M04.1 | Ordinary and reflected shifts | M01.1, M01.2, M02.4 | [ShiftExamples](../lean/ErdosStraus/ShiftExamples.lean) · [ShiftSix](../lean/ErdosStraus/ShiftSix.lean) · [ShiftedValuation](../lean/ErdosStraus/ShiftedValuation.lean) · [ThirdShiftFamily](../lean/ErdosStraus/ThirdShiftFamily.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M04.2 | Additional cofactor tests and their exact scope | M01.2, M02.4, M05.1 | [ThreeShiftFrontier](../lean/ErdosStraus/ThreeShiftFrontier.lean) · [PrimeFrontierExtension](../lean/ErdosStraus/PrimeFrontierExtension.lean) · [CompositeShiftExample](../lean/ErdosStraus/CompositeShiftExample.lean) · [PrimeParameterExtension](../lean/ErdosStraus/PrimeParameterExtension.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M04.3 | Nested divisors and the class 13 modulo 16 | M04.2 | [PrimeDivisorChildren](../lean/ErdosStraus/PrimeDivisorChildren.lean) · [DivisorClassTest](../lean/ErdosStraus/DivisorClassTest.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M04.4 | Minimum quartets when the triple test fails | M04.3 | [PrimeMinimumSeparation](../lean/ErdosStraus/PrimeMinimumSeparation.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M04.T | Exhibit a minimum quartet when a triple at the same denominator fails | M04.1, M04.2, M04.3, M04.4 | [PrimeFrontier](../lean/ErdosStraus/Modules/PrimeFrontier.lean) · [check-prime-minimum-separation](../computations/check-prime-minimum-separation.py) | [Verified](../verification/20261217T132016.102233Z/result.json) |

## M05 · [Quadratic families and completion counts](../lean/ErdosStraus/Modules/QuadraticCounts.lean)

| Check | Acceptance | Uses | Build targets or scripts | Last evidence |
| --- | --- | --- | --- | --- |
| M05.1 | Binary completions and residue witnesses | M01.1, M01.2, M04.1 | [BinaryCompletionCount](../lean/ErdosStraus/BinaryCompletionCount.lean) · [QuadraticFrontier](../lean/ErdosStraus/QuadraticFrontier.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M05.2 | Counting by characters and passing to powers | M01.1, M05.1 | [QuadraticCompletionLaw](../lean/ErdosStraus/QuadraticCompletionLaw.lean) · [PowerSubsequence](../lean/ErdosStraus/PowerSubsequence.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M05.3 | Progressions producing almost-prime candidates | M01.1, M04.1 | [QuadraticAlmostPrimes](../lean/ErdosStraus/QuadraticAlmostPrimes.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M05.T | Realize arbitrary multiplicity on a quadratic progression | M05.1, M05.2, M05.3 | [QuadraticCounts](../lean/ErdosStraus/Modules/QuadraticCounts.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |

## M06 · [Sieve bounds for polynomial values](../lean/ErdosStraus/Modules/PolynomialSieve.lean)

| Check | Acceptance | Uses | Build targets or scripts | Last evidence |
| --- | --- | --- | --- | --- |
| M06.1 | Distinct witnesses from polynomial factors | M01.1, M01.2 | [PolynomialShiftTransfer](../lean/ErdosStraus/PolynomialShiftTransfer.lean) · [BinomialShiftSieve](../lean/ErdosStraus/BinomialShiftSieve.lean) · [DistinctShiftWitnesses](../lean/ErdosStraus/DistinctShiftWitnesses.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M06.2 | Finite intersections, moments and cutoff errors | M06.1 | [FiniteSieveMoment](../lean/ErdosStraus/FiniteSieveMoment.lean) · [PolynomialShiftSieve](../lean/ErdosStraus/PolynomialShiftSieve.lean) · [LogarithmicSieve](../lean/ErdosStraus/LogarithmicSieve.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M06.3 | Density on powers and odd polynomials | M01.1, M05.2, M06.1 | [BinomialDensity](../lean/ErdosStraus/BinomialDensity.lean) · [OddPolynomialDensity](../lean/ErdosStraus/OddPolynomialDensity.lean) · [ProgressionDensity](../lean/ErdosStraus/ProgressionDensity.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M06.T | Pass from shift witnesses to a density conclusion | M06.1, M06.2, M06.3 | [PolynomialSieve](../lean/ErdosStraus/Modules/PolynomialSieve.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |

## M07 · [Multiplicity and polynomial families](../lean/ErdosStraus/Modules/PolynomialFamilies.lean)

| Check | Acceptance | Uses | Build targets or scripts | Last evidence |
| --- | --- | --- | --- | --- |
| M07.1 | Quadratic values, prime indices and simultaneous numerators | M02.2, M05.2, M05.3, M06.1, M06.2, M06.3 | [QuantitativeQuadratic](../lean/ErdosStraus/QuantitativeQuadratic.lean) · [QuantitativeOddPowers](../lean/ErdosStraus/QuantitativeOddPowers.lean) · [SimultaneousNumerators](../lean/ErdosStraus/SimultaneousNumerators.lean) · [ResidualPrimeMultiplicity](../lean/ErdosStraus/ResidualPrimeMultiplicity.lean) · [QuadraticAlmostPrimeMultiplicity](../lean/ErdosStraus/QuadraticAlmostPrimeMultiplicity.lean) · [PrimeIndexSubfamily](../lean/ErdosStraus/PrimeIndexSubfamily.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M07.2 | Cubic factors, substitutions and quartic obstructions | M06.1, M06.2, M07.1 | [CubicFactorTransfer](../lean/ErdosStraus/CubicFactorTransfer.lean) · [CubicPermutationSubstitution](../lean/ErdosStraus/CubicPermutationSubstitution.lean) · [CyclotomicRatioFamilies](../lean/ErdosStraus/CyclotomicRatioFamilies.lean) · [QuarticSymmetry](../lean/ErdosStraus/QuarticSymmetry.lean) · [QuarticShiftObstruction](../lean/ErdosStraus/QuarticShiftObstruction.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M07.3 | Denominator clusters and prime squares | M02.2, M04.2, M05.2, M06.1, M06.2, M06.3, M07.1 | [QuadraticRatioClusters](../lean/ErdosStraus/QuadraticRatioClusters.lean) · [PrimeSquareGap](../lean/ErdosStraus/PrimeSquareGap.lean) · [ResidualRatioClusters](../lean/ErdosStraus/ResidualRatioClusters.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M07.4 | Split primes, prescribed denominators and amplification | M06.1, M06.2, M07.1 | [ScaledFirstDenominator](../lean/ErdosStraus/ScaledFirstDenominator.lean) · [IdealPrimeMertens](../lean/ErdosStraus/IdealPrimeMertens.lean) · [SeededFirstDenominator](../lean/ErdosStraus/SeededFirstDenominator.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M07.T | Show that prime squares escape any fixed first-denominator gap | M07.1, M07.2, M07.3, M07.4 | [PolynomialFamilies](../lean/ErdosStraus/Modules/PolynomialFamilies.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |

## M08 · [Binary exceptions and extremal profiles](../lean/ErdosStraus/Modules/BinaryExceptions.lean)

| Check | Acceptance | Uses | Build targets or scripts | Last evidence |
| --- | --- | --- | --- | --- |
| M08.1 | Integral ratios and numerator nine | M04.2 | [BinaryRatioRigidity](../lean/ErdosStraus/BinaryRatioRigidity.lean) · [BinaryNineExceptions](../lean/ErdosStraus/BinaryNineExceptions.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M08.2 | Projection and extremal signed sequences | — | [BinaryExceptionProjection](../lean/ErdosStraus/BinaryExceptionProjection.lean) · [BinaryExceptionExtremal](../lean/ErdosStraus/BinaryExceptionExtremal.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M08.3 | The adjacent denominator at gap nine | M01.2, M05.2, M06.1, M06.2, M07.4 | [AdjacentGapNine](../lean/ErdosStraus/AdjacentGapNine.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M08.T | Detect a genuine obstruction after reducing the fraction | M08.1, M08.2, M08.3 | [BinaryExceptions](../lean/ErdosStraus/Modules/BinaryExceptions.lean) · [check-binary-secondary-terms](../computations/check-binary-secondary-terms.py) | [Verified](../verification/20261217T132016.102233Z/result.json) |

## M09 · [The smallest first denominator](../lean/ErdosStraus/Modules/MinimumDenominators.lean)

| Check | Acceptance | Uses | Build targets or scripts | Last evidence |
| --- | --- | --- | --- | --- |
| M09.1 | Smallest-denominator success at prime inputs | M01.1, M02.2, M06.1, M06.2 | [PrimeMinimumResults](../lean/ErdosStraus/PrimeMinimumResults.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M09.2 | Exact counts and exceptions at gap four | M01.2, M04.2, M05.1, M05.2, M05.3, M06.1, M06.2, M07.3 | [GapFourAsymptotic](../lean/ErdosStraus/GapFourAsymptotic.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M09.3 | Transfer a quantitative lower bound with its hypothesis | M01.2, M04.2, M05.1, M05.2, M05.3, M06.1, M06.2, M07.3 | [SharpGapFourTransfer](../lean/ErdosStraus/SharpGapFourTransfer.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M09.T | Check the prime progression specialization of the harmonic theorem | M09.1, M09.2, M09.3 | [MinimumDenominators](../lean/ErdosStraus/Modules/MinimumDenominators.lean) · [verify-minimum-count-sharp-endpoint](../structure/verify-minimum-count-sharp-endpoint.py) | [Verified](../verification/20261217T132016.102233Z/result.json) |

## M10 · [Consecutive first denominators](../lean/ErdosStraus/Modules/PrimeWindows.lean)

| Check | Acceptance | Uses | Build targets or scripts | Last evidence |
| --- | --- | --- | --- | --- |
| M10.1 | Type I and Type II witnesses | M06.2, M07.3, M07.4, M08.2, M09.1 | [FourPrimeShifts](../lean/ErdosStraus/FourPrimeShifts.lean) · [FourPrimeFourierDepth](../lean/ErdosStraus/FourPrimeFourierDepth.lean) · [FourPrimeBothTypes](../lean/ErdosStraus/FourPrimeBothTypes.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M10.2 | Expanding windows and height bounds | M09.1, M10.1 | [FourPrimeGrowingWindow](../lean/ErdosStraus/FourPrimeGrowingWindow.lean) · [ConsecutiveSieveHeightLaw](../lean/ErdosStraus/ConsecutiveSieveHeightLaw.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M10.3 | Exact counts, divisors and character averages | M05.1, M06.2, M07.4, M10.1 | [PrimePositionCounts](../lean/ErdosStraus/PrimePositionCounts.lean) · [ActualDivisorSpectrum](../lean/ErdosStraus/ActualDivisorSpectrum.lean) · [PrimePositionPoissonKernel](../lean/ErdosStraus/PrimePositionPoissonKernel.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M10.T | Recover both solution types on a window of first denominators | M10.1, M10.2, M10.3 | [PrimeWindows](../lean/ErdosStraus/Modules/PrimeWindows.lean) · [check-four-prime-shifts](../computations/check-four-prime-shifts.py) · [check-type-i-height](../computations/check-type-i-height.py) · [check-prime-position-counts](../computations/check-prime-position-counts.py) | [Verified](../verification/20261217T132016.102233Z/result.json) |

## M11 · [Frequencies at the first three positions](../lean/ErdosStraus/Modules/PositionLaws.lean)

| Check | Acceptance | Uses | Build targets or scripts | Last evidence |
| --- | --- | --- | --- | --- |
| M11.1 | Classify gap seven and count positive solutions | M06.2, M07.4, M09.1, M10.1, M10.3 | [PrimePositionCubicSymmetry](../lean/ErdosStraus/PrimePositionCubicSymmetry.lean) · [PrimePositionHalfDensity](../lean/ErdosStraus/PrimePositionHalfDensity.lean) · [PrimePositionPositiveHalf](../lean/ErdosStraus/PrimePositionPositiveHalf.lean) · [PrimePositionSevenGCD](../lean/ErdosStraus/PrimePositionSevenGCD.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M11.2 | The joint law at the first two positions | M06.2, M07.4, M09.1, M10.1, M10.3, M11.1 | [PrimePositionThreeEighths](../lean/ErdosStraus/PrimePositionThreeEighths.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M11.3 | Gaps nine and eleven and bounds for the third position | M06.2, M07.4, M09.1, M10.1, M10.3, M11.1 | [PrimePositionQuinticSymmetry](../lean/ErdosStraus/PrimePositionQuinticSymmetry.lean) · [PrimePositionElevenLower](../lean/ErdosStraus/PrimePositionElevenLower.lean) · [PrimePositionSixteenPercent](../lean/ErdosStraus/PrimePositionSixteenPercent.lean) · [PrimePositionNineGCDDensity](../lean/ErdosStraus/PrimePositionNineGCDDensity.lean) · [PrimePositionThirdBounds](../lean/ErdosStraus/PrimePositionThirdBounds.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M11.4 | Stabilizers and powers of three | M06.2, M07.4, M09.1, M10.1, M10.3, M11.1, M11.3 | [PrimePositionStabilizer](../lean/ErdosStraus/PrimePositionStabilizer.lean) · [PrimePositionThreePowerLaw](../lean/ErdosStraus/PrimePositionThreePowerLaw.lean) · [PrimePositionThreePowerErrors](../lean/ErdosStraus/PrimePositionThreePowerErrors.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M11.T | Recover frequency 3/8 at the second position among all primes | M11.1, M11.2, M11.3, M11.4 | [PositionLaws](../lean/ErdosStraus/Modules/PositionLaws.lean) · [check-first-two-doubling](../computations/check-first-two-doubling.py) · [check-third-position-laws](../computations/check-third-position-laws.py) · [check-gap-eleven-density](../computations/check-gap-eleven-density.py) · [check-seven-gcd-densities](../computations/check-seven-gcd-densities.py) | [Verified](../verification/20261217T132016.102233Z/result.json) |

## M12 · [Long runs of exact doubling](../lean/ErdosStraus/Modules/Runs.lean)

| Check | Acceptance | Uses | Build targets or scripts | Last evidence |
| --- | --- | --- | --- | --- |
| M12.1 | Construct a single prime progression for a whole run | M06.1, M06.2, M07.4, M09.1, M10.1, M10.3, M11.1 | [PrimePositionCountLift](../lean/ErdosStraus/PrimePositionCountLift.lean) · [PrimePositionRunProgression](../lean/ErdosStraus/PrimePositionRunProgression.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M12.2 | Abundance and scarcity at growing lengths | M06.2, M07.4, M09.1, M10.1, M10.3, M11.1, M11.3, M12.1 | [PrimePositionRareRuns](../lean/ErdosStraus/PrimePositionRareRuns.lean) · [PrimePositionWindowDensity](../lean/ErdosStraus/PrimePositionWindowDensity.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M12.3 | Quantitative lengths and the cost of a common modulus | M06.1, M09.1, M10.1, M10.3, M12.1 | [ExplicitRunIntervalResults](../lean/ErdosStraus/ExplicitRunIntervalResults.lean) · [PrimePositionCompositeCost](../lean/ErdosStraus/PrimePositionCompositeCost.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M12.T | Reconcile sparse runs with a lower bound in dyadic intervals | M12.1, M12.2, M12.3 | [Runs](../lean/ErdosStraus/Modules/Runs.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |

## M13 · [Scaling and primitive solutions](../lean/ErdosStraus/Modules/Scaling.lean)

| Check | Acceptance | Uses | Build targets or scripts | Last evidence |
| --- | --- | --- | --- | --- |
| M13.1 | Recover the primitive scale and count the lifts | M10.3 | [PrimitiveScaleCounts](../lean/ErdosStraus/PrimitiveScaleCounts.lean) · [ScaledDivisorCount](../lean/ErdosStraus/ScaledDivisorCount.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M13.2 | Amplification on progressions and the model at thirteen | M01.1, M06.3, M10.3, M13.1 | [ScaleAmplificationDensity](../lean/ErdosStraus/ScaleAmplificationDensity.lean) · [ScaleThirteen](../lean/ErdosStraus/ScaleThirteen.lean) · [ScaleThirteenDivisors](../lean/ErdosStraus/ScaleThirteenDivisors.lean) · [GapSupportedScales](../lean/ErdosStraus/GapSupportedScales.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M13.3 | Compare scaled runs with adjacent denominators | M01.1, M06.1, M09.1, M10.1, M10.3 | [PrimeRunScaleContrast](../lean/ErdosStraus/PrimeRunScaleContrast.lean) · [ManyNearFirstDenominators](../lean/ErdosStraus/ManyNearFirstDenominators.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M13.T | Check the number of completions at a prescribed scaled denominator | M13.1, M13.2, M13.3 | [Scaling](../lean/ErdosStraus/Modules/Scaling.lean) · [check-scaled-completions](../computations/check-scaled-completions.py) | [Verified](../verification/20261217T132016.102233Z/result.json) |

## M14 · [Least successful prime multipliers](../lean/ErdosStraus/Modules/PrimeMultipliers.lean)

| Check | Acceptance | Uses | Build targets or scripts | Last evidence |
| --- | --- | --- | --- | --- |
| M14.1 | Both branches of the exact divisor criterion | M05.1 | [PrimeMultiplierComplete](../lean/ErdosStraus/PrimeMultiplierComplete.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M14.2 | Distribution of the first success and composite values | M05.1, M09.1 | [PrimeMultiplierDistribution](../lean/ErdosStraus/PrimeMultiplierDistribution.lean) · [PrimeMultiplierCompositeAtoms](../lean/ErdosStraus/PrimeMultiplierCompositeAtoms.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M14.3 | Cost of a common search cutoff | M05.1, M06.1, M09.1, M10.3, M12.1 | [PrimeMultiplierCost](../lean/ErdosStraus/PrimeMultiplierCost.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M14.4 | Restrict residual primes to two search ranges and certify sharp separation constants | M01.3, M14.1 | [PrimeMultiplierResidual](../lean/ErdosStraus/PrimeMultiplierResidual.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M14.5 | Force the unique divisor at competing gaps sharing a large factor | M05.1 | [PrimeMultiplierRigidity](../lean/ErdosStraus/PrimeMultiplierRigidity.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M14.6 | Isolate one successful product simultaneously at all numerators from 4 through K | M14.2, M14.5 | [PrimeMultiplierSupport](../lean/ErdosStraus/PrimeMultiplierSupport.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M14.7 | Realize all normalized residue classes and characterize periodic filters | M14.6 | [PrimeMultiplierResidues](../lean/ErdosStraus/PrimeMultiplierResidues.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M14.8 | Defeat every fixed bound on the cofactor of a prime gap factor | M14.4, M14.7 | [PrimeMultiplierBarrier](../lean/ErdosStraus/PrimeMultiplierBarrier.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M14.9 | Exclude square residues and lift unit roots to a common modulus | M05.1 | [PrimeMultiplierSquare](../lean/ErdosStraus/PrimeMultiplierSquare.lean) · [PrimeMultiplierSquareClass](../lean/ErdosStraus/PrimeMultiplierSquareClass.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M14.10 | Prescribe a common isolated minimum across every unit square class | M14.6, M14.9 | [PrimeMultiplierSquareSupport](../lean/ErdosStraus/PrimeMultiplierSquareSupport.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M14.11 | Test filters depending on both the prime class and the multiplier | M14.10, M14.4 | [PrimeMultiplierSixClasses](../lean/ErdosStraus/PrimeMultiplierSixClasses.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M14.12 | Constrain exceptional divisors when the rigidity bound is weakened | M14.5 | [PrimeMultiplierCollision](../lean/ErdosStraus/PrimeMultiplierCollision.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M14.T | Recover the criterion at four and disprove a uniform search guarantee | M14.1, M14.10, M14.11, M14.12, M14.2, M14.3, M14.4, M14.5, M14.6, M14.7, M14.8, M14.9 | [PrimeMultipliers](../lean/ErdosStraus/Modules/PrimeMultipliers.lean) · [check-prime-multipliers](../computations/check-prime-multipliers.py) · [check-isolated-multipliers](../computations/check-isolated-multipliers.py) · [check-isolation-exceptions](../computations/check-isolation-exceptions.py) | [Verified](../verification/20261217T132016.102233Z/result.json) |

## M15 · [Discrepancy transfer across numerators](../lean/ErdosStraus/Modules/Discrepancies.lean)

| Check | Acceptance | Uses | Build targets or scripts | Last evidence |
| --- | --- | --- | --- | --- |
| M15.1 | Opposite signs, joint valuations and weighted counts | M05.1, M06.2, M07.4, M09.1, M10.1, M10.3, M11.1 | [PrimePositionOppositeBias](../lean/ErdosStraus/PrimePositionOppositeBias.lean) · [PrimePositionBiasCylinder](../lean/ErdosStraus/PrimePositionBiasCylinder.lean) · [PrimePositionDyadicWeight](../lean/ErdosStraus/PrimePositionDyadicWeight.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M15.2 | Single ratios, pairs of gaps and ordered blocks | M09.1, M15.1 | [PrimePositionGapThreeRatio](../lean/ErdosStraus/PrimePositionGapThreeRatio.lean) · [PrimePositionRatioPairs](../lean/ErdosStraus/PrimePositionRatioPairs.lean) · [PrimePositionGapPhases](../lean/ErdosStraus/PrimePositionGapPhases.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M15.3 | Power patterns for both counts separately | M05.1, M09.1, M15.1 | [PrimePositionPerfectPowerCounts](../lean/ErdosStraus/PrimePositionPerfectPowerCounts.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M15.T | Retain density 1/8 with a positive logarithmic count threshold | M15.1, M15.2, M15.3 | [Discrepancies](../lean/ErdosStraus/Modules/Discrepancies.lean) · [check-paired-discrepancies](../computations/check-paired-discrepancies.py) | [Verified](../verification/20261217T132016.102233Z/result.json) |

## M16 · [Inferring exponents from observed counts](../lean/ErdosStraus/Modules/InverseRows.lean)

| Check | Acceptance | Uses | Build targets or scripts | Last evidence |
| --- | --- | --- | --- | --- |
| M16.1 | Reconstruct slopes and detect ambiguous labels | M15.1, M15.3 | [PrimePositionObservedSpectrum](../lean/ErdosStraus/PrimePositionObservedSpectrum.lean) · [PrimePositionLabelRecovery](../lean/ErdosStraus/PrimePositionLabelRecovery.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M16.2 | Test entire rows and detect one-ratio false positives | M06.2, M07.4, M09.1, M10.1, M10.3, M11.1, M15.1, M15.3, M16.1 | [PrimePositionAllRowDensity](../lean/ErdosStraus/PrimePositionAllRowDensity.lean) · [PrimePositionSampleSharpness](../lean/ErdosStraus/PrimePositionSampleSharpness.lean) · [PrimePositionAnyPowerCounts](../lean/ErdosStraus/PrimePositionAnyPowerCounts.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M16.3 | Recover a common slope and bound the nearest failure | M06.2, M07.4, M09.1, M10.1, M10.3, M11.1, M15.1, M15.3, M16.1, M16.2 | [PrimePositionBlindSlopeTest](../lean/ErdosStraus/PrimePositionBlindSlopeTest.lean) · [PrimePositionNearestMismatch](../lean/ErdosStraus/PrimePositionNearestMismatch.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M16.4 | Dependence between two gaps | M15.2, M16.2 | [PrimePositionJointPowerGaps](../lean/ErdosStraus/PrimePositionJointPowerGaps.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M16.5 | Curvature and upper atoms of the normalized ratio | M16.1, M16.2 | [RowCurvature](../lean/ErdosStraus/RowCurvature.lean) · [UpperRatioAtoms](../lean/ErdosStraus/UpperRatioAtoms.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M16.T | Separate the adjacent joint law from the independence benchmark | M16.1, M16.2, M16.3, M16.4, M16.5 | [InverseRows](../lean/ErdosStraus/Modules/InverseRows.lean) · [check-inverse-rows](../computations/check-inverse-rows.py) · [check-joint-power-gaps](../computations/check-joint-power-gaps.py) | [Verified](../verification/20261217T132016.102233Z/result.json) |

## M17 · [Near equality of two solution counts](../lean/ErdosStraus/Modules/NearEquality.lean)

| Check | Acceptance | Uses | Build targets or scripts | Last evidence |
| --- | --- | --- | --- | --- |
| M17.1 | Convert the threshold to a finite sum | M06.2, M07.4, M09.1, M10.1, M10.3, M11.1, M15.1, M15.3, M16.1 | [PrimePositionFlatTail](../lean/ErdosStraus/PrimePositionFlatTail.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M17.2 | Compare the actual Type II counts at the same prime | M16.2, M17.1 | [PrimePositionSlowCounts](../lean/ErdosStraus/PrimePositionSlowCounts.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M17.3 | Conditional law of the excess exponent | M17.1 | [PrimePositionFlatExcess](../lean/ErdosStraus/PrimePositionFlatExcess.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M17.4 | Match the square-root lower and upper estimates | M17.1 | [PrimePositionFlatWindow](../lean/ErdosStraus/PrimePositionFlatWindow.lean) · [PrimePositionFlatUpper](../lean/ErdosStraus/PrimePositionFlatUpper.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M17.5 | Bound the size of each qualifying prime | M17.2 | [PrimePositionFlatHeight](../lean/ErdosStraus/PrimePositionFlatHeight.lean) | [Verified](../verification/20261217T132016.102233Z/result.json) |
| M17.T | Specialize the count law to 364/p versus 4/p and audit its decay rate | M17.1, M17.2, M17.3, M17.4, M17.5 | [NearEquality](../lean/ErdosStraus/Modules/NearEquality.lean) · [check-flat-row-tail](../computations/check-flat-row-tail.py) | [Verified](../verification/20261217T132016.102233Z/result.json) |
