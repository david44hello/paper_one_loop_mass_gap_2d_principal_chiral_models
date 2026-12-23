-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.SharpO4Operators
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.PolymerGasDefs
import PCMMassGap.Proofs.LinearSubstitutionProof
import PCMMassGap.Proofs.GaussianProductProof
import PCMMassGap.Proofs.SmallBallVolumeProof
import PCMMassGap.Proofs.TensorPowerProof
import PCMMassGap.Proofs.TorusGreenProof
import PCMMassGap.Proofs.LaplaceFirstCorrectionProof
import PCMMassGap.Proofs.KoteckyPreissProof
import Mathlib

/-!
# Outside facts that are proved here

* `generalClusterBlockFacts`: the Haar volume of a small ball in a compact matrix group.
* `generalCompactGroupFacts`: every irreducible representation occurs in a tensor power of a faithful one that is closed under conjugation.
* `generalLaplaceWickGreenFacts`: the Green function of the square torus at `0`, and the first correction in the method of Laplace.
* `koteckyPreissFacts`: the cluster expansion of a finite polymer gas under the criterion of Kotecky and Preiss.
* `SharpO4ScalarOperators.toClusterBlockInputs`: Lemmas B.1 and D.1 of `[SharpO4]` are proved, so Lemmas 4.1 and 4.2 are enough.
-/

@[expose] public section

namespace PCMMassGap

/-- The small-ball volume. -/
theorem generalClusterBlockFacts : GeneralClusterBlockFacts := ⟨compact_lie_small_ball_vol_proof⟩

/-- Tensor powers contain all irreducible representations. -/
theorem generalCompactGroupFacts : GeneralCompactGroupFacts := ⟨Proofs.brauer_burnside_compact_proof⟩

/-- The Green function of the torus and the first correction in the method of Laplace. -/
theorem generalLaplaceWickGreenFacts : GeneralLaplaceWickGreenFacts :=
  ⟨Proofs.torus_green_existence_and_asymp_proof, laplace_unique_min_first_correction_proof⟩

/-- The cluster expansion of Kotecky and Preiss. -/
theorem koteckyPreissFacts : KoteckyPreissFacts := ⟨kotecky_preiss_finite_empty_bg_proof⟩

/-- The scalar block operators give all inputs from `[SharpO4]`. -/
theorem SharpO4ScalarOperators.toClusterBlockInputs (h : SharpO4ScalarOperators) : SharpO4ClusterBlockInputs :=
  ⟨h.sharpO4_scalar_operators, sharpO4_appB_linear_substitution_proof, sharpO4_appD_gaussian_product_proof⟩

end PCMMassGap
