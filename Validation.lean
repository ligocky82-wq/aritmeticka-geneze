import AritmetickaGeneze
namespace UDG.MassRatio
-- The observed numerical interval is separate and is not an input of the model.
-- NIST CODATA 2022: 5.446170214889(94) × 10^-4.
-- Compare with an interval of ten standard uncertainties (not a probability claim).
def obsN : Int := 5446170214889
def obsD : Int := 10000000000000000
def tenUncertaintyN : Int := 940

theorem model_below_observed_interval : modelMe*obsD <
    modelMp*(obsN-tenUncertaintyN) := by decide

-- Relative discrepancy in parts per million: between -0.282 and -0.280 ppm.
theorem relative_ppm_interval :
    280*modelMp*obsN < 1000000000*(modelMp*obsN-modelMe*obsD) ∧
    1000000000*(modelMp*obsN-modelMe*obsD) < 282*modelMp*obsN := by decide

end UDG.MassRatio

namespace UDG.Validation
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
open UDG.GeometricClosure UDG.MassRatio
def alphaRefN : Int := 137035999177
def alphaRefD : Int := 1000000000
theorem alpha_ppb :
    17115*num*alphaRefN < 10^15*(num*alphaRefN-alphaInvNumerator*alphaRefD) ∧
    10^15*(num*alphaRefN-alphaInvNumerator*alphaRefD) < 17117*num*alphaRefN := by decide
theorem mass_ppm :
    281218*modelMp*obsN < 10^12*(modelMp*obsN-modelMe*obsD) ∧
    10^12*(modelMp*obsN-modelMe*obsD) < 281220*modelMp*obsN := by decide
end UDG.Validation


namespace UDG.Validation
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
open UDG.MassRatio
def referenceProduct : ℚ :=
  ((alphaRefN : ℚ) / alphaRefD - 137) * ((obsD : ℚ) / obsN - 1836)
theorem reference_distinct :
    referenceProduct = 7483198096029823973 / 1361542553722250000000 ∧
    referenceProduct < UDG.ResidualTransfer.scale := by
  rw [UDG.ResidualTransfer.scale_exact.2]
  norm_num [referenceProduct, alphaRefN, alphaRefD, obsD, obsN]
end UDG.Validation
