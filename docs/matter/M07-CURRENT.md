# M07 – externí porovnání kandidátů (2. 1. 2027)

Marek Ligocký · doplněk k [uzavřenému M07](M07.md)

## Konstrukce a nezávislé porovnání

Vstupem je původní zmrazený registr 3 078 adres, nikoli fyzikální model. Porovnání je jednosměrné: zdroje níže se používají pouze k evidenci, nejsou předávány do generátoru. Původní SHA-256 registru kandidátů `2d4306ead658e1691b6e30e83de1e880da73edcb2b8f077358d23ba387ed03d6` a nativních adres `82d6e3486527570ee40b2111e8215724f30ca9ebd74d14a1cd8375f78ad1462b` jsou nezměněny.

## 1. NUBASE – úplné porovnání základních stavů

NUBASE2020: 5 843 záznamů, 3 558 základních stavů (i=0).
NUBASE2026: 6 151 záznamů, 3 725 základních stavů (i=0).
Řádky jsou spojeny přes dvojici (Z,A); další jaderné stavy jsou vedeny samostatně.
Statusy `nonhash_field` = alespoň jeden neprázdný údaj bez označení odhadu # (hmotnostní exces nebo poločas, vč. jeho nejistoty); `estimated_only` = odhad # bez takového údaje; `empty_fields` = obě pole prázdná; `absent` = nenalezen základní řádek.
Status nonhash není ekvivalent potvrzeného pozorování; může zahrnovat např. nestabilitu vůči emisi částic nebo nejisté přiřazení.

| Rozsah | Adresy | Nonhash | Pouze # | Prázdná pole | Mimo NUBASE2026 |
|---|---:|---:|---:|---:|---:|
| Historický horizont | 3025 | 34 | 135 | 2 | 2854 |
| Extrapolace | 53 | 1 | 0 | 0 | 52 |
| Celkem | 3078 | 35 | 135 | 2 | 2906 |

V NUBASE2020 bylo z celého registru již 140 adres (15 s alespoň jedním neodhadovaným polem, 125 s odhadovanými poli). V NUBASE2026 je všech těchto 140 a dalších 32 adres. Publikovaná pozorování Am-231, Lr-251 a Bk-235 jsou zachována jako samostatný příznak z předchozího auditu. Například Bk-235 je podle primárního oznámení z dubna 2026 pozorován, a přitom v NUBASE2026 má obě sledovaná pole označená #. Og-295 byl v NUBASE2020 již veden a není novým výsledkem evidence; jeho zařazení do tabulky samo nepotvrzuje objev.

## 2. Porovnání s fyzikálními modely RIPL-4

Použity tři odlišné modely publikované v recenzované literatuře a distribuované v knihovně IAEA RIPL-4: FRDM2012 (9318 teoretických hmotností), WS4 (10237), BSkG3 (8485). Modely využívají mimo jiné společnou experimentální evidenci a nejsou třemi statisticky nezávislými pozorováními. Zahrnuty pouze skutečně vypočtené hodnoty sloupce Mth, nikoli přidané empirické hodnoty Mexp.

| Mimo NUBASE2026 | Celkem |
|---|---:|
| Mimo NUBASE2026 | 2906 |
| V alespoň jedné teoretické tabulce | 605 |
| Mimo všechny tři teoretické tabulky | 2301 |
| Z těchto 2301 adres má Z>N | 2231 |
| Všechny tři modely: S_n, S_p, S_2n, S_2p > 0 | 98 |
| Alespoň dva modely: všechny čtyři energie > 0 a žádný dostupný nekladný výsledek | 120 |

Absence teoretického řádku znamená pouze chybějící tabulkový výpočet. Zejména koncentrace 2231 adres s Z>N vysvětluje, proč má rozsáhlá skupina chybějící pokrytí v těchto modelech; v registru zůstává samostatně bez prohlášení za fyzikálně obsazená jádra.

Výpočet energií v auditu používá atomové hmotnostní excesy Mth v keV, zaokrouhlené hmotnostní excesy neutronu (8071 keV) a atomu vodíku (7289 keV):

- S_n(Z,A) = Mth(Z,A-1) + 8071 - Mth(Z,A);
- S_p(Z,A) = Mth(Z-1,A-1) + 7289 - Mth(Z,A);
- obdobně pro dva nukleony.

`positive_four` = všechny čtyři hodnoty jsou vypočitatelné a kladné. `nonpositive` = alespoň jedna vypočitatelná hodnota je nekladná. `incomplete` = chybí sousední hmotnost, žádná známá hodnota není nekladná. Posuzuje se střední hodnota modelu bez zavádění dalších prahů a bez propagace jeho nejistoty. Čtyři kladné energie znamenají, že konkrétní čtyři emisní kanály jsou v tomto testu energeticky uzavřeny; další způsoby rozpadu a dobu života tento audit netestuje. Nejde o nový aritmetický filtr ani o přenos parametrů do Geneze.

## 3. Extrapolace a kandidátní priority

Z 53 extrapolací má 52 chybějící základní řádek NUBASE2026; všech 52 má teoretický hmotnostní výpočet. Z nich 14 prošlo testem kladných čtyř energií v alespoň dvou modelech bez nekladného výsledku třetího; 1 ze 14 prošel ve všech třech.

Šest dříve označených adres se dvěma empirickými kotvami:

| Aritmetická adresa | NUBASE2026 | FRDM2012 | WS4 | BSkG3 |
|---|---|---|---|---|
| Z118-A296 | mimo | + | + | + |
| Z119-A297 | mimo | + | + | mimo |
| Z120-A299 | mimo | + | + | mimo |
| Z120-A300 | mimo | + | + | mimo |
| Z120-A301 | mimo | + | + | mimo |
| Z123-A308 | mimo | nekladná | nekladná | mimo |

+ = všechny čtyři separační energie kladné. BSkG3 zde končí u Z=118, proto absence řádků u vyšších protonových čísel není záporným výsledkem tohoto modelu. Pořadí priorit je uvedeno pouze v externím registru, původní aritmetické adresy i jejich štítky zůstávají nezměněny. Všechny extrapolace byly již předtím teoreticky tabulkově pokryty alespoň FRDM2012 a WS4: nelze je označit za první teorii těchto konkrétních adres.

## 4. Reprodukce a zdroje

- [Kompletní porovnání 3078 adres](../../research/matter/audit/current_comparison.csv)
- [Seznam 120 prioritních adres](../../research/matter/audit/current_priority.csv)
- [Strojový souhrn](../../research/matter/audit/current_comparison_summary.txt)
- [Nezávislý výpočet](../../research/matter/audit/compare_current.py)
- [Index NUBASE2020](../../research/matter/audit/nubase2020_status_index.csv)
- [Index NUBASE2026](../../research/matter/audit/nubase2026_status_index.csv)
- [Výběr potřebných hmotností RIPL-4](../../research/matter/audit/ripl4_model_mass_subset.csv)

```sh
python3 research/matter/audit/compare_current.py
git diff --exit-code -- research/matter/audit/current_comparison.csv research/matter/audit/current_priority.csv research/matter/audit/current_comparison_summary.txt
# Volitelná autentizace indexů proti původnímu obsahu pěti níže uvedených souborů:
python3 research/matter/audit/compare_current.py --raw-dir /path/to/source_files
```

Dvojí lokální běh vytvořil totožné výstupy; samostatná kontrola indexů proti úplným získaným textům všech pěti zdrojů prošla. Indexy NUBASE používají číslování řádků od 0; RIPL-4 od 1. RIPL-4 index obsahuje pouze adresy kandidátů a potřebné sousedy; nepřítomnost Mth byla určena prohledáním celých tří vstupních souborů. Původní soubory užité ke kontrole:

- Kondev et al., NUBASE2020, Chinese Physics C 45 (2021) 030001, DOI [10.1088/1674-1137/abddae](https://doi.org/10.1088/1674-1137/abddae); [nubase_4.mas20.txt](https://www-nds.iaea.org/amdc/ame2020/nubase_4.mas20.txt).
- Kondev et al., NUBASE2026, Chinese Physics C 50 (2026) 120001, DOI [10.1088/1674-1137/aebced](https://doi.org/10.1088/1674-1137/aebced); [nubase_1.mas26](https://amdc.impcas.ac.cn/masstables/Ame2026/nubase_1.mas26).
- Möller et al., Nuclear ground-state masses and deformations: FRDM(2012), ADNDT 109–110 (2016) 1–204, DOI [10.1016/j.adt.2015.10.002](https://doi.org/10.1016/j.adt.2015.10.002); [mass-frdm12.dat](https://github.com/IAEA-NDS/RIPL-4/blob/main/masses/mass-frdm12.dat), Git blob `368e2eef06110fe57a61f36ace2b0dc6145e09a8`.
- Wang et al., Physics Letters B 734 (2014) 215; [mass-ws4.dat](https://github.com/IAEA-NDS/RIPL-4/blob/main/masses/mass-ws4.dat), Git blob `5968a64b0b7f858ac254c792e3e540d1556b6d05`.
- Grams et al., European Physical Journal A 59 (2023) 270; [mass-bskg3.dat](https://github.com/IAEA-NDS/RIPL-4/blob/main/masses/mass-bskg3.dat), Git blob `452d675aee606c0a47e382593d43d88f621e99f8`.
- Primární oznámení [Am-231 a Bk-235](https://english.cas.cn/newsroom/research-news/202604/t20260416_1157440.shtml) a [Lr-251](https://english.imp.cas.cn/news/ln/202212/t20221208_325392.html).

Porovnání je úplné v rozsahu uvedených pěti tabulek, nikoli úplnou rešerší všech jednotlivých publikací. Výpočet a fyzikální porovnání zůstávají oddělené od Lean certifikace aritmetické kostry a od M01–M06.
