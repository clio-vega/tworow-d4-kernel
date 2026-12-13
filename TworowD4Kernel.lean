/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.AbacusRibbon
import TworowD4Kernel.AtypeColength
import TworowD4Kernel.AffineAdditive
import TworowD4Kernel.AdamsDilation
import TworowD4Kernel.ArithKernel
import TworowD4Kernel.UdKPKernel
import TworowD4Kernel.B0modKernel
import TworowD4Kernel.CompensationLemma
import TworowD4Kernel.CrossRankOneBead
import TworowD4Kernel.CrossRankTwoBead
import TworowD4Kernel.Fp2Irreducible
import TworowD4Kernel.GaussianUnitSum
import TworowD4Kernel.GreedyChain
import TworowD4Kernel.HalfspaceOrder
import TworowD4Kernel.Rearrangement
import TworowD4Kernel.HalfWidthL1
import TworowD4Kernel.PadicNoRoot
import TworowD4Kernel.PhiNonvanishing
import TworowD4Kernel.PrefixSignSum
import TworowD4Kernel.QuantumInteger
import TworowD4Kernel.ReciprocityCertificate
import TworowD4Kernel.ReciprocityFamily
import TworowD4Kernel.RegionMultiplicity
import TworowD4Kernel.RibbonTranspose
import TworowD4Kernel.RobinHood
import TworowD4Kernel.RootMultiplicityProduct
import TworowD4Kernel.Convolution
import TworowD4Kernel.DominanceIdeal
import TworowD4Kernel.LabelledBlocks
import TworowD4Kernel.TypedBlocks
import TworowD4Kernel.TwoRowZeroOne
import TworowD4Kernel.LemmaF
import TworowD4Kernel.MConvexExchange
import TworowD4Kernel.MetricCriterion
import TworowD4Kernel.MigrationPotential
import TworowD4Kernel.MinorBound
import TworowD4Kernel.MotegiOrder
import TworowD4Kernel.MotegiOrderTailCount
import TworowD4Kernel.SortedSubsetBridge
import TworowD4Kernel.SublevelMConvex
import TworowD4Kernel.SymmetricExchange
import TworowD4Kernel.SnpLatticePoints
import TworowD4Kernel.Maya
import TworowD4Kernel.NonCyclotomicRoot
import TworowD4Kernel.ProductFormObstruction
import TworowD4Kernel.SignedProductFormObstruction
import TworowD4Kernel.AbstractFactorObstruction
import TworowD4Kernel.UnitCircleObstruction
import TworowD4Kernel.SelfReciprocal
import TworowD4Kernel.SignedCount
import TworowD4Kernel.SubsetIdentityGeneralC
import TworowD4Kernel.WindowLemma
import TworowD4Kernel.WindowBridge
import TworowD4Kernel.ThreeRowC1Boundary
import TworowD4Kernel.ThreeRowC2Boundary
import TworowD4Kernel.ThreeRowC3Boundary
import TworowD4Kernel.ThreeRowC4Boundary
import TworowD4Kernel.ThreeRowC4InteriorN4
import TworowD4Kernel.DiscreteConcavity
import TworowD4Kernel.LemmaT
import TworowD4Kernel.TailSum
import TworowD4Kernel.WindowSumPFtwo
import TworowD4Kernel.CapacityL1
import TworowD4Kernel.CyclicAscent
import TworowD4Kernel.IndexModelBridge
import TworowD4Kernel.TableauReduction
import TworowD4Kernel.CollapseMultiplier
import TworowD4Kernel.ContentDictionary
import TworowD4Kernel.RegionCondition
import TworowD4Kernel.PointDiagonalNoGo
import TworowD4Kernel.HeadExclusionRootsOfUnity
import TworowD4Kernel.TypeDependenceLocus
import TworowD4Kernel.CFactorisation
import TworowD4Kernel.BoundaryTwoTerm
import TworowD4Kernel.RhoShiftVanishing
import TworowD4Kernel.BoundaryEmptyIndex
import TworowD4Kernel.GrowthConfluence
import TworowD4Kernel.LemmaD
import TworowD4Kernel.SlideSwitch
import TworowD4Kernel.SlideSwitchGeneral
import TworowD4Kernel.SlideSwitchReverse
import TworowD4Kernel.SlideIteration
import TworowD4Kernel.StdSlide
import TworowD4Kernel.StdSlideBridge
import TworowD4Kernel.PhiOut
import TworowD4Kernel.SlidesColsBridge
import TworowD4Kernel.PhiGlue
import TworowD4Kernel.Destd
import TworowD4Kernel.RowsSlidesBridge
import TworowD4Kernel.ChainInj
import TworowD4Kernel.RankList
import TworowD4Kernel.Q597G1
import TworowD4Kernel.Q597G1Lift
import TworowD4Kernel.Q597D1
import TworowD4Kernel.Q597G1k1
import TworowD4Kernel.Q597D
import TworowD4Kernel.Q597Img
import TworowD4Kernel.Q597Cells
import TworowD4Kernel.Q597Hex
import TworowD4Kernel.Q597Fan
import TworowD4Kernel.Q597FanStep
import TworowD4Kernel.Q585ArmDisj
import TworowD4Kernel.Q585ArmDisjReg
import TworowD4Kernel.Q585ArmDisjEngine
import TworowD4Kernel.Q585BracketDeletion
import TworowD4Kernel.Q585Iota
import TworowD4Kernel.Q585IotaComplement
import TworowD4Kernel.Q585IotaRotation
import TworowD4Kernel.Q585ReflHex
import TworowD4Kernel.Q585InvFrames
import TworowD4Kernel.Q585RevStep
import TworowD4Kernel.Q585RevStepC
import TworowD4Kernel.Q585RigLattice
import TworowD4Kernel.Q585RigCounts
import TworowD4Kernel.Q585Tele
import TworowD4Kernel.Q585LR2Index
import TworowD4Kernel.Q602PrefixLemma
import TworowD4Kernel.Q602Interleave
import TworowD4Kernel.Q602Remove
import TworowD4Kernel.Q602Corner
import TworowD4Kernel.Q602RemoveB
import TworowD4Kernel.Q602RowLen
import TworowD4Kernel.Q602LeaveMu
import TworowD4Kernel.Q602Semistandard
import TworowD4Kernel.Q602Budget
import TworowD4Kernel.SixVertexNoninv
import TworowD4Kernel.AbsorbingPole
import TworowD4Kernel.MatrixUnitsFromRaising

/-!
# Two-row / three-row `d = 4` fiber-vanishing kernels

Root aggregator. This module contains no declarations of its own; it exists so that
`import TworowD4Kernel` pulls in the whole development.

The two arithmetic kernel lemmas of the `b ≡ 1 (mod 4)` proof
(`descFactorial_eq_factorial_mul_self_mul_choose_pred` and
`padicValNat_two_factorial_two_mul`) used to be stated *here*. They now live in the leaf
module `TworowD4Kernel.ArithKernel`, which this file re-exports, so their fully qualified
names are unchanged. The move was forced: `D0ClosedForms` needs the doubling identity, and
the root reaches `D0ClosedForms` transitively via
`SubsetIdentityGeneralC → NumberLemmaC2`, so stating them here made the import graph
cyclic and `lake build` failed outright.

Note that `CompensationLemma`, `D0ClosedForms`, `Fp2Irreducible`, `GaussianUnitSum`,
`HookKummerLemmas`, `NumberLemmaC2`, `PadicNoRoot` and `QuantumInteger` are reached either
transitively through the imports above or by the `TworowD4Kernel.+` glob in `lakefile.toml`,
which is what `lake build` actually builds.
-/
