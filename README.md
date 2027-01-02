# Aritmetická geneze / Arithmetic Genesis

**Marek Ligocký · nezávislý badatel / independent researcher**  
Verze 0.1 · Lean 4.19.0 · Mathlib 4.19.0 · MIT

Jednotná diskrétní konstrukce od slov 0 a 1 přes aritmetickou genezi, prvočíselné adresy a fázovou strukturu až k celočíselné geometrii a společnému modelu dvou bezrozměrných fyzikálních veličin.

## Rozšíření: Aritmetická geneze hmoty (pracovní větev)

- [Koncepce formálního rozšíření](docs/matter/CONCEPT.md) · [registr mezioborových mostů](docs/matter/BRIDGES.tsv) · [konsolidační revize 1. 1. 2027](docs/matter/REVISION-2027-01-01.md).
- [M00: společný adresní a modulární zákon](docs/matter/M00.md) · [M03: redukce generátoru slov a výběrového intervalu](docs/matter/M03.md) · [Lean M03](MatterM03.lean) · [M05: Gramův překryv a první průchod](docs/matter/M05.md) · [Lean M05](MatterM05.lean) · [Lean adresní a fázový most](Matter.lean) · [audit závislostí](MatterAudit.lean).
- [M06: nulové kanály a krystalické báze](docs/matter/M06.md) · [Lean M06](MatterM06.lean) · [závěrečná certifikace M00–M07](https://github.com/ligocky82-wq/aritmeticka-geneze/actions/runs/53286166540) · 199 vět M00/M03/M05/M06, 614 auditovaných deklarací, nezměněný registr M07.
- [M03: certifikovaná rovnost šesti rodin a jediné S](https://github.com/ligocky82-wq/aritmeticka-geneze/actions/runs/53276255810) · 79 vět M03, 506 auditovaných deklarací, nezměněný registr.
- [M07: zmrazený registr a reprodukce](docs/matter/M07.md) · [uzávěrka současné etapy](docs/matter/CONCEPT.md#3-uzávěrka-současné-etapy-rozhodnutí-2-1-2027) · [certifikovaný stav 2. 1. 2027](https://github.com/ligocky82-wq/aritmeticka-geneze/actions/runs/53266365904).
- [Výpočetní registr adres](research/matter/core/native_addresses.csv) · [registr kandidátů a predikcí](research/matter/audit/candidates.csv). Historický snapshot a stav aktuálního ověření jsou evidovány odděleně od konstrukce.

## Dokumentace a kompletní důkazový korpus

- **[Stáhnout monografii — Aritmetická geneze v0.1: úplný konstrukční vývoj](docs/Aritmeticka-geneze-v0.1.pdf)** · 42 stran, 40 navazujících matematických odvození, výpočty a diagramy. [Krátký deklarační průvodce](docs/guide/Aritmeticka-geneze-register-v0.1.pdf).
- **[Kompletní ověřený zdrojový kód Lean](https://github.com/ligocky82-wq/aritmeticka-geneze/tree/2e92b8770ee3fa58a25d692ecf8e34eec037fbe8)** · 7 matematických modulů.
- **[Společný vstup AritmetickaGeneze.lean](AritmetickaGeneze.lean)** · [deklarační index](Declarations.tsv) · [původ zdrojů](PROVENANCE.md).
- **[Protokol ověření Lean](https://github.com/ligocky82-wq/aritmeticka-geneze/actions/runs/51960859392)** · 2 573 vět v auditovaném jádře, 259 přísně auditovaných nativních kořenů. [Samostatná referenční validace](docs/Validation.md).

## Výsledky a přínos konstrukce

| Oblast | Formálně ověřený výsledek |
|---|---|
| Geneze ze slov | Klasifikace vratného celočíselného operátoru a přesná orbita jednotkových slov. |
| Pellova algebra | Přechod, inverze, střídání normy ±1, determinantová báze, dvojtik a kompenzace 1,0,1. |
| Prvočíselné adresy | Úplná klasifikace a přesný počet pro libovolný konečný horizont; dědění a první mez přesnosti q². |
| Rezidua | Rekonstrukce obsazení z rozdílů reziduí, bilance přechodu mezi patry, konečná inverze a zpětná rekonstrukce rastru. |
| Geneze II | Dvě polarity, čtyři fáze, společná perioda 4k, přenos adres a zákon fázové asymetrie. |
| Kompozice X/Y/Z | Shoda modulů, generátorů, počtů, reziduí, rekonstrukcí a Pellova dvojtiku pro každé patro a prefix. |
| Geometrie Knihy II | Šest orientací, všech 36 Gramových součinů, rozklad úplné události a přesný návrat Pellova měřítka. |
| Fyzikální modely | Dva racionální odečty ze společného geometrického registru H a jejich přesný obousměrný reziduální přenos. |
| Atomová adresace | Injektivní certifikát deklarovaných atomových stavů, stopová identita h(Z) a zákon kapacity 2n². |

**Specifický přínos** spočívá v konstrukčním propojení uvedených oblastí jediným kořenem a ve formálně certifikovaných kompozicích. Geneze sleduje vedle výsledku jeho vznik, jeho děděnou adresu, odstraněnou větev, fázi a možnost přesného návratu.

```text
[] a [()] → dvojice slov → T(p,q) = (p+2q, p+q) → P=T²
   ├─ X / Y / Z: rastr, prvočíselné vrstvy, počty, rezidua, inverze
   │    └─ Geneze II: polarita, čtyři fáze, dědění, nové adresy
   └─ Kniha II: směrové transporty, komutátory, Gramova bilance
        └─ úplná událost → návrat g = 408 → společný H
             ├─ α⁻¹ = 137 + 1/H
             └─ μ = mₚ/mₑ = 1836 (1 + H/(2g²))
                    ⇅ přesný reziduální přenos
```

## Dvě veličiny, jeden invariant

Úplná událost má přesný rozklad 14712 = 14688 + 24. Obnovené Pellovo měřítko je g=408 a p₈=577. Pětisložkový geometrický odečet Knihy II dává H=22070756/794529.

| Výstup modelu | Přesný zlomek | Relativní rozdíl vůči pevné referenci CODATA 2022 |
|---|---:|---:|
| α⁻¹ | 3024488101/22070756 | −0,01712 ppb |
| mₑ/mₚ | 36018648/66135755417 | −0,28122 ppm |

Oba racionální odečty používají definovanou geometrii, váhy a přímou projekci Knihy II. Měřené hodnoty vstupují samostatně do validační vrstvy.

**(α⁻¹ − 137)(μ − 1836) = p₂²/(q₂²q₈) = 3/544.**

Přenos t ↦ 3/(544t) je jednoznačný na nenulových racionálních reziduích a zachovává kladnost. Dvojí aplikace obnovuje původní hodnotu. Společný H se z rovnice vyruší.

- [Kompletní kompozice X/Y/Z a Geneze II](https://github.com/ligocky82-wq/aritmeticka-geneze/blob/2e92b8770ee3fa58a25d692ecf8e34eec037fbe8/AritmetickaGeneze/GenesisII.lean#L2452)
- [Jednotná geneze adres, kapacity, řádu a fáze](https://github.com/ligocky82-wq/aritmeticka-geneze/blob/2e92b8770ee3fa58a25d692ecf8e34eec037fbe8/AritmetickaGeneze/GenesisII.lean#L2027)
- [Společný geometrický a fyzikální odečet](https://github.com/ligocky82-wq/aritmeticka-geneze/blob/2e92b8770ee3fa58a25d692ecf8e34eec037fbe8/AritmetickaGeneze.lean#L219)
- [Přesný součin reziduí](https://github.com/ligocky82-wq/aritmeticka-geneze/blob/2e92b8770ee3fa58a25d692ecf8e34eec037fbe8/AritmetickaGeneze.lean#L286) · [involuce](https://github.com/ligocky82-wq/aritmeticka-geneze/blob/2e92b8770ee3fa58a25d692ecf8e34eec037fbe8/AritmetickaGeneze.lean#L305) · [obousměrný přenos](https://github.com/ligocky82-wq/aritmeticka-geneze/blob/2e92b8770ee3fa58a25d692ecf8e34eec037fbe8/AritmetickaGeneze.lean#L315)

## Reprodukce / Reproduction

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

Přísná uzávěra 259 nativních kořenů Geneze II: 10 087 dosažených deklarací, 0 zakázaných analytických závislostí. Úplný audit sleduje také historické srovnávací vrstvy; používá standardní logické axiomy Lean (propext, Quot.sound, Classical.choice). Vlastní axiomy a nedokončené důkazy jsou kontrolovány zdrojovým auditem.

Aritmetická geneze je samostatný konstrukční projekt; auditní projekt TASA je veden nezávisle. Historické názvy jmenných prostorů zachovávají dohledatelnost původních důkazů.

## English summary

Arithmetic Genesis is a single formally verified discrete construction linking unit words, reversible Pell dynamics, four phase branches, inherited prime-address layers, exact finite classification, residual transport and inverse reconstruction. Its geometric branch implements six oriented commutators and a complete Gram/event decomposition from Book II. Two rational physical-model readouts share the recovered Pell scale and a five-term geometric normalization H. The exact product of their residuals is 3/544; division by either nonzero residual recovers the other through a rational involution.

The project's contribution is the integrated constructive architecture and its mechanically checked links, including the precise model invariant. See the [explanatory PDF](docs/Aritmeticka-geneze-v0.1.pdf), [complete verified Lean source](https://github.com/ligocky82-wq/aritmeticka-geneze/tree/2e92b8770ee3fa58a25d692ecf8e34eec037fbe8), [build record](https://github.com/ligocky82-wq/aritmeticka-geneze/actions/runs/51960859392), and [fixed-reference validation](docs/Validation.md).
