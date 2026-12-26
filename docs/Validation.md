# Samostatná validace / Separate validation

Výhradně soubor Validation.lean přijímá referenční čísla použitá při porovnání. Zdrojové hodnoty pro tuto reprodukci pocházejí ze zadání a doprovodných certifikátů. Jde o pevné referenční hodnoty CODATA 2022, nikoli kontrolu aktuálního vydání. Relativní rozdíl je model / reference − 1.

| Model | Referenční hodnota | Relativní rozdíl |
|---|---:|---:|
| α⁻¹ | 137.035999177 | −0.01712 ppb |
| mₑ/mₚ | 0.0005446170214889 | −0.28122 ppm |

Číselná blízkost sama nepotvrzuje fyzikální identifikaci. Hmotnostní poměr vychází pod intervalem deseti standardních nejistot dle dodaného certifikátu. Validation.lean ověřuje intervaly celočíselným křížovým násobením. Neobsahuje zpětnou kalibraci.

Only Validation.lean uses these fixed comparison values. The model is below both references. The mass ratio lies below the supplied ten-standard-uncertainty interval. The comparisons are arithmetic checks and do not fit model parameters.

Pro převrácený poměr μ použijeme přesně obsD/obsN. Součin referenčních reziduí je 7483198096029823973 / 1361542553722250000000 ≈ 0.005496117676. Je přibližně o 0.337066 % nižší než modelových 3/544. Jde o porovnání centrálních hodnot bez propagace nejistot.

The product from the two reference central values is about 0.337066% below the model invariant. This is a comparison of residuals after subtraction, not a relative error estimate for either original observable.
