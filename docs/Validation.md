# Samostatná validace / Separate validation

Výhradně soubor Validation.lean přijímá referenční čísla použitá při porovnání. Zdrojové hodnoty pro tuto reprodukci pocházejí ze zadání a doprovodných certifikátů. Jde o pevné referenční hodnoty CODATA 2022, nikoli kontrolu aktuálního vydání. Relativní rozdíl je model / reference − 1.

| Model | Referenční hodnota | Relativní rozdíl |
|---|---:|---:|
| α⁻¹ | 137.035999177 | −0.01712 ppb |
| mₑ/mₚ | 0.0005446170214889 | −0.28122 ppm |

Číselná blízkost sama nepotvrzuje fyzikální identifikaci. Hmotnostní poměr vychází pod intervalem deseti standardních nejistot dle dodaného certifikátu. Validation.lean ověřuje intervaly celočíselným křížovým násobením. Neobsahuje zpětnou kalibraci.

Only Validation.lean uses these fixed comparison values. The model is below both references. The mass ratio lies below the supplied ten-standard-uncertainty interval. The comparisons are arithmetic checks and do not fit model parameters.
