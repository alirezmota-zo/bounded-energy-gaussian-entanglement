import LeanChecker
open Lean

#eval do
  for m in ["Links", "Marginals", "ShiftCycle", "CycleFactor", "Extremes", "RingEntropy", "Skew", "TiltGap", "Repeat", "Blind", "Network", "Spectra", "WalkMoments", "LogTail", "EntropyBound", "Thermal", "SpectralIntegral", "VonUpper", "FixedParity", "Reflections", "VectorOrbits", "OrbitCounts", "ParityGap", "GroupGap", "TestFlag", "ProductLift", "LocalSwitch", "ShearModes", "Bridge", "Compression", "Leakage", "Cube", "CubeWalsh", "CubeBounds", "AdaptedBasis", "Representatives", "RowEstimate", "TensorRows", "Restriction", "Sector", "Existence", "Growing"] do
    IO.println s!"Replaying {m}"
    replayFromImports m.toName
  IO.println "All 42 modules passed LeanChecker.replayFromImports."
