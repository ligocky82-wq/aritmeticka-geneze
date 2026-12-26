# aritmeticka-geneze
Aritmetická geneze — exact discrete construction from the binary seed to two dimensionless physical models. Lean 4.19.0.

**Pracovní verze / Work in progress**

Marek Ligocký | v0.1.0-rc.1 | Lean 4.19.0 · Mathlib 4.19.0 | MIT

[English](#english) · [Původ zdrojů / Sources](PROVENANCE.md) · [Geometrie H](docs/GeometrickyUzaver.md) · [Rastr](docs/Geneze_rastr.png)

## Česky

Jeden vstup [AritmetickaGeneze.lean](AritmetickaGeneze.lean) sdružuje aritmetiku, geometrické konstrukce a dva přesné modelové výpočty. Stačí místní kopie projektu a závislosti z Lake. Původní projekt TASA se neimportuje. Při společném použití s historickými soubory by kolidovala část názvů.

```text
[] a [()] → spojování slov → T(p,q)=(p+2q,p+q) → P=T²
  ├─ X: návrat, prvočíselné vrstvy, slova, konečná inverze
  ├─ Y: bit, počet, kapacita → Z: horizont, rezidua, masky
  ├─ Geneze II: dvě polarity, čtyři fáze, dědění, první výskyt
  └─ UDG: prostorové vložení P → šest orientací → Gramova matice
       └─ úplná událost a fázový odečet → g a společný H
            ├─ hrubá hodnota + 1/H → model α⁻¹
            └─ přímá váhová projekce → model mₑ/mₚ
```

Pellova orbita je společný základ. Fyzikální výpočty nevyžadují všechny věty o prvočíslech. Při přenosu zachováváme rozdíl mezi délkou slova a pořadím označených bloků. Jednoznačnost kroku platí v dané rodině při splnění hypotéz věty G_generator_unique.

| Kontrola | Deklarace |
|---|---|
| Slova a celočíselná orbita | UDG.GeometricClosure.blocks_orbit, common_orbit, phase_orbit |
| Shoda X/Y/Z v každé vrstvě | TASA.LeanComplete.complete_composition |
| Prvočíselný filtr a hranice přesnosti | TASA.AppendixY.Final.native_count_exact, TASA.AppendixZ.first_failure |
| Polarita a fáze | TASA.GenezeII.Polarization.phase_polarity_table, TASA.GenezeII.Unified.unified_generation |
| Dědění a reziduum | TASA.GenezeII.Inheritance.address_transport, TASA.GenezeII.NativeResidual.residue_determines_birth |
| Komutátor Knihy II a všech 36 skalárních součinů | UDG.GeometricClosure.book_comm, gram_all |
| Oba modely | UDG.GeometricClosure.joint_readout, UDG.MassRatio.five_terms |

**Konstrukční pravidla.** Tři směry v ℤ⁴, orientace oběhů, rovnoměrný zdvih, okolí 3³, pět členů H, přiřazení vah a výběr přímé projekce jsou součásti modelu. Kniha II v3.2 je uvádí zejména v kapitolách 5–9, 18 a 19, definicích 19.12 a 19.21 a postulátu 19.24. Alternativní čtení ve větě projection_choice_matters dává odlišný výsledek. Samotná algebra nezaručuje jedinečnost fyzikální interpretace.

**Výsledky.** Úplná čtvercová norma 14712 = 14688 + 24 dává g = (14712 − 24)/36 = 408. Pro x = 577 je H = 27 + g/x + 169/(4x) − 1/x − 2/(27g) = 22070756/794529. Obě větve sdílejí jediný pár num, den. Model α⁻¹ = 137 + 1/H dává 3024488101/22070756. Přímá projekce mₑ/mₚ = 1/[1836(1 + H/(2g²))] dává 36018648/66135755417. Jde o přesné poměry s kladnými jmenovateli. Odchylky od referencí jsou odděleny v [validaci](docs/Validation.md). Nativní výpočet neobsahuje měření ani π-normalizaci.

### Společná identita obou modelů

Pro μ = mₚ/mₑ je první reziduum 1/H a druhé H·p₂²/(q₂²q₈). Vynásobením H vypadne.

**(α⁻¹ − 137)(μ − 1836) = p₂²/(q₂²q₈) = 9/(4·408) = 3/544.**

V prostoru kladných racionálních reziduí platí v obou směrech t ↦ (3/544)/t. Dvojí aplikace vrací t. Pro každé nenulové t má rovnice t·u = 3/544 právě jedno racionální řešení. Důkazy jsou v UDG.ResidualTransfer, zejména product_invariant, transfer_unique, involution a both_directions. H je společné oběma modelům, takže druhé reziduum není nezávislým ověřením prvního. Srovnání s měřením je ve validaci.

## Reprodukce / Reproduction

Linux, elan, Git, curl, Python 3. Z čisté kopie spusťte tyto příkazy v kořeni projektu. Run these commands from a fresh project checkout.

```sh
elan toolchain install "$(cat lean-toolchain)"
export LEAN_NUM_THREADS=1
lake exe cache get
lake build
lake env lean AritmetickaGeneze.lean
lake env lean Audit.lean
lake env lean Validation.lean
python3 check.py
```

Audit vytváří GenesisII.tsv a Dependencies.tsv. První část reprodukuje kontrolu 259 kořenů Geneze II. Druhá prochází typy a těla deklarací všech sedmi modulů, kontroluje axiomy a vypisuje počty knihovních závislostí. X používá i Nat.totient a Nat.primeCounting při porovnání s běžným počítáním. Přísný zákaz Nat.totient se vztahuje na devět nativních vrstev Geneze II a kontrolované výstupy modelů. Žádný závěr o RH se nepřenáší.

## English

The project exposes one entry point backed by six internal modules, AritmetickaGeneze.lean. It combines the unit-word generator, Pell dynamics, finite prime filters, residual inversion, two polarities, four phases, inheritance and Book II geometry. The two readouts share one orbit and one Gram construction. The prime theorems form a parallel branch and are not required inputs for the numerical readouts.

The spatial embedding, five-term rule, assignment of particle weights and direct projection are explicit modeling choices. The exact identities certify their arithmetic. They do not establish a unique physical law or exact agreement with observation. See [validation](docs/Validation.md) for the separate comparison. Audit.lean checks the original 259 roots, traverses the combined module and checks selected model closures. Validation.lean is downstream only. The Python check recomputes all 36 Gram entries, both shifts in each orientation and both ratios with integers and fractions.

For μ = mₚ/mₑ, eliminating the shared H gives (α⁻¹ − 137)(μ − 1836) = 3/544. Division of this exact Pell scale by either positive residual uniquely recovers the other. The map is involutive. The observed central values give a different product.
