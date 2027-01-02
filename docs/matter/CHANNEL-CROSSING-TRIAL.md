# Aritmetický předěl tří jaderných kanálů – výzkumný doplněk M07

2. 1. 2027 · návaznost na M00, M03, M05, M06 a [M07-CURRENT](M07-CURRENT.md). Původní generátor, referenční horizont a zmrazené soubory M07 se nemění. Toto je zkouška pravidla před případnou formalizací v Lean.

## 1. Nativní odvození

Z dvojtiku Root vychází p=3, q=2, s=p+q=5 a R=3Z−2N=5Z−2A. Jde o souřadnice certifikované v [M00](M00.md). Tři již definované směry mají následující elementární změny:

| směr | krok v (Z,N) | změna R | bezprostřední oboustranný předěl |
|---|---|---:|---|
| izobara | (+1,−1) | +5 | `abs(R) < 5` |
| izotop | (0,+1) | −2 | `abs(R) < 2` |
| izoton | (+1,0) | +3 | `abs(R) < 3` |

V každém směru hodnoty R tvoří aritmetickou posloupnost s krokem d. Jediný stav R=0, pokud je dosažitelný, nebo dva sousední stavy bezprostředně po obou stranách nuly jsou přesně ty s |R|<|d|. Platí v celočíselné doméně; při průsečíku s existujícím adresním registrem může některý hraniční stav chybět. Žádné dodatečné fyzikální číslo ani váha nevstupuje do výběru.

Přesný nulový kanál má jednoznačný tvar

    R=0 <=> Z=2k, N=3k, A=5k.

Při nativním přesunu (Z,N)→(Z+6,N+9) roste k o 3. Jedna přirozená vrstva ΔA=15 tudíž obsahuje nejvýše tři po sobě jdoucí adresy nulového kanálu. V modelu se R=0 nekomprimuje na cyklus j: odečet zůstává D=k. Tři směry mají různé šířky předělu, ale jednu společnou nulovou osu. Pravidlo |R|<2 automaticky splňuje všechna tři oboustranná pravidla.

## 2. Kontrola všech 5713 původních nativních adres

Nejprve byly vypočteny a zmrazeny výsledky [native_selection_trial.py](../../research/matter/experimental/native_selection_trial.py), SHA-256 výstupu `6c12dbaa6cb88c0b6b2a14b747fe8a35197814e0b0312a0fd7d5f026ea8a95ab`. Pouze poté byly spojeny s externím katalogem a prioritním seznamem. Jde o retrospektivní zkoušku již známého M07 seznamu, nikoli slepý test nezávislé nové hypotézy. Již před tímto pokusem byl znám výskyt malých R mezi prioritami.

| Pravidlo | Počet nativních adres A≤309 | Shoda se snapshotem 2023 | Prioritních z původních 120 | Extrapolací 295–309 | Prioritních z původních 14 extrapolací |
|---|---:|---:|---:|---:|---:|
| Všechny adresy | 5713 | 2635 | 120 | 53 | 14 |
| První průchod C | 2082 | 1851 | 51 | 53 | 14 |
| Obě cesty F∩C | 1679 | 1504 | 37 | 53 | 14 |
| První adresa nejblíže R=0 v F∩C | 307 | 281 | 9 | 15 | 9 |
| Oboustranný izobarický předěl | 548 | 505 | 12 | 20 | 11 |
| Přesný R=0 | 61 | 56 | 2 | 3 | 2 |

Oboustranný izobarický předěl v historickém horizontu A≤294: 528 adres, 505 shod se snapshotem, 512 s alespoň jedním sledovaným neodhadovaným polem NUBASE2026 (hodnota 513 v hlavním souhrnu zahrnuje Og-295). Mezi shodami se snapshotem je alespoň jedna adresa každého ze 118 prvků. V blocích Z=1–29, 30–59, 60–89 je postupně 130/130, 135/135 a 135/135 shod; pro Z=90–118 je 105/128. Toto je pokrytí vybraného předělu, nikoli úplná reprodukce všech izotopových rodin.

Přesný R=0: všech 58 historických adres (Z=2,4,…,116) má v NUBASE2026 alespoň jedno sledované pole bez označení odhadu; 56 z nich bylo ve snapshotu 2023, další dvě (Ds-275 a Cn-280) mají v NUBASE2026 odhadovaný hmotnostní exces a poločas bez #. Tyto evidenční štítky samy neprokazují experimentální pozorování.

Z první extrapolační vrstvy 295–309 pokrývá oboustranný izobarický předěl 20 nativních adres, z toho 19 je mimo NUBASE2026 a 11 prošlo alespoň dvěma hmotnostními modely bez nekladného výsledku třetího. Mezi nimi je 10 adres nových Z, pokrývajících všechny čtyři dřívější prioritní hodnoty Z=119,120,122,124. Pravidlo současně obsahuje také adresy Z=121 a Z=123 bez této podpory. Samo o sobě tedy nevytřídí přesně všech 120 priorit ani právě ony čtyři prvky. Ostatní předem definované aritmetické diagnostiky jsou v [úplném strojovém souhrnu](../../research/matter/experimental/native_selection_evaluation.csv).

## 3. Jeden další přirozený blok A=310–324

Z předchozího ΔA=15 vyplývá právě jeden sousední blok. [channel_crossing_trial.py](../../research/matter/experimental/channel_crossing_trial.py) bez jakéhokoli importu fyzikální tabulky vyprodukoval 49 adres F∩C v novém bloku. Celý export byl zmrazen před externí kontrolou (SHA-256 `4cb6638becf3c2691255bec8caed201c500d249c9fad56f362bfb5c08f218e5f`).

| Pravidlo | Adresy v novém bloku | Externí souhlas ≥2 modelů, žádný nekladný |
|---|---:|---:|
| F∩C | 49 | 7 |
| Izobarický předěl | 16 | 7 |
| Izotonický předěl | 10 | 6 |
| Izotopický předěl | 7 | 3 |
| Přesné R=0 | 3 | 3 |

Zde je výpočet skutečně před následnou kontrolou daného bloku. Externí kontrola používá stejná pravidla M07 pro čtyři separační energie, stejné verze tabulek RIPL-4, bez přenosu do generátoru. Všech 49 adres leží mimo NUBASE2026. Úplná tabulková kontrola zjistila 7 vyhovujících adres; **všech 7 leží uvnitř čistě aritmeticky vybrané šestnáctice předělu**.

| Z | A, vyhovující adresy | R |
|---:|---|---|
| 124 | 310 | 0 |
| 126 | 313,314,315 | 4,2,0 |
| 128 | 319,320 | 2,0 |
| 130 | 324 | 2 |

BSkG3 končí u Z=118; zde jde o souhlas FRDM2012 a WS4 v rámci stejného testu jako M07, nikoli o tři nezávislá pozorování. Souhlas je teoretická podpora příslušných čtyř emisních kanálů, nikoli důkaz stability, života jádra nebo objevu prvku. Tyto adresy již mají výpočty v obou fyzikálních modelech; novinkou v tomto projektu je jejich získání z další aritmetické vrstvy.

V úseku 295–324 je přesná nulová řada Z=118,120,122,124,126,128 s A=295,300,305,310,315,320. Og-295 je v katalogu dřívější tentative/evidovaná položka, ne nový potvrzený objev. Pět následných adres je mimo NUBASE2026 a u všech je souhlas FRDM2012 i WS4 ve čtyřech separačních energiích. Jde o přímé aritmetické pokračování nulové osy přes dva již definované moduly ΔA=15.

## 4. Fáze a mez selekce

Pro liché Z má izotopický předěl dvě polohy R=+1 a R=−1. Jejich komprimované adresy v M00 jsou j=(Z div 2) mod 4 a j+1 mod 4. Přechod z 3 do 0 nastává právě pro Z≡7 mod 8. Tato podmínka je přesná aritmetická identita, ale historická evidence obsahuje adresy ze všech čtyř fázových tříd. Kandidát Z127-A317 v dalším bloku má přechodovou fázi 3, avšak v obou fyzikálních modelech vychází alespoň jedna nekladná separační energie. Podmínka samotného návratu fáze tedy nenahrazuje fyzikální selekci. Výsledky ji nedovolují vydávat za nový univerzální zákon obsazení.

Výsledek: doložen společný aritmetický předěl tří směrů a systematická úzká nulová řada, se silným pokrytím v uvedené evidenci a s podporou v následující vrstvě. Úplný výběr 120 dřívějších priorit není odvozen; pro širší rodiny mimo předěl nadále chybí nativní energetický selektor. Nepřidávat empiricky zvolené vylučovací podmínky, neformulovat novou Lean větu o fyzikální existenci jader.

## 5. Reprodukce

Z kořene repozitáře:

```sh
python3 research/matter/experimental/native_selection_trial.py
python3 research/matter/experimental/evaluate_native_selection_trial.py
python3 research/matter/experimental/channel_crossing_trial.py
python3 research/matter/experimental/evaluate_channel_crossing_trial.py
# Volitelně znovu ověřit kompaktní index proti původním kompletním RIPL-4 datům:
python3 research/matter/experimental/evaluate_channel_crossing_trial.py /path/to/ripl4
```

[Nový blok – všech 49 adres](../../research/matter/experimental/next_block_comparison.csv) a [kompaktní externí index](../../research/matter/experimental/next_block_model_mass_subset.csv). Zdroje, modelová konvence a SHA jednotlivých originálních RIPL-4 blobů jsou v [M07-CURRENT](M07-CURRENT.md). Všechna členství F,C,X,F∩C,F∪C∪X do A≤294 zůstávají shodná i při výpočtu do A=324; SHA-256 původního registru a kandidátů nezměněny. Nový blok je veden zvlášť, není součástí 3078 zmrazených adres M07.
