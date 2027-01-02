# Aritmetická geneze hmoty – koncepce Lean

**Autor výzkumu: Marek Ligocký · revize 2. 1. 2027**

Rozšíření existujícího repozitáře, nikoli nová soustava axiomů. Jeden kořen, hierarchie odvození a registr kandidátů. Nové větve se připojují k původním typům, definicím a větám a dokumentují společnou konstrukci, změnu notace nebo nový aspekt. Dosavadní vydání v0.1.0 zůstává nezměněno.

## 1. Referenční korpus

- [Zmrazená Geneze II v TASA-matematika](https://github.com/ligocky82-wq/TASA-matematika/tree/d35611fbb62a85cb0a04f49052e8b83b9fefb7b8), commit d35611fbb62a85cb0a04f49052e8b83b9fefb7b8.
- [Existující samostatná aritmetická geneze včetně fyzikálních odečtů](https://github.com/ligocky82-wq/aritmeticka-geneze/tree/dcba4689c2de42b1cced44184bc3838cd1081889), commit dcba4689c2de42b1cced44184bc3838cd1081889.
- [Původ zdrojů](../../PROVENANCE.md) a původní deklarační index.
- [Ishango](https://github.com/ligocky82-wq/ishango-pell): historická modulární větev; rekonstrukci skalárního návratu A oddělit od návratu celé Pellovy matice.
- [BRIDGES.tsv](BRIDGES.tsv): dohledané páry zdrojových a lokálních deklarací, včetně commitů, řádků a role. Rozšíření M00 přidává samostatné odkazy na Ishango a přesné podmínky návratu. Přímý odkaz na upstream a volání již integrované deklarace má přednost před druhou implementací. Původní jmenné prostory zůstávají z důvodu provenance, audit TASA není konstrukčním vstupem.

## 2. Jedna hierarchie

```text
0,1 -> Root (vratný tik, fáze, determinant)
    -> X / Y / Z (slova, adresace, rezidua, inverze, horizont)
    -> Geneze II (4 fáze, dvě polarity, dědičnost, společný registr)
         |                         |
         |                         +-> prvotní adresa / modulární návrat
         +-> Kniha II: 3 roviny, 6 orientací, Gram, 4 zdvihy
              |                         |
              |                         +-> částice, konstanty, atom
              +-> společný registr Z,N,R,D
                   |-> nuklidy / izobary / izotopy / izotony
                   |-> jaderné hmotnosti / vazby / rozpady
                   +-> krystaly / difrakce / materiály

aritmetická konstrukce -> zmrazený výstup -> samostatný empirický audit
```

Žádná větev neimportuje empirický katalog nebo výstupy validační vrstvy. Dosavadní Mathlib 4.19.0 zůstává technickým důkazovým prostředím; nové konstrukční moduly nepřidávají matematický či měřený vstup z jiného aparátu. Požaduje se kontrola tranzitivních závislostí konkrétních deklarací. Standardní logické axiomy Lean (propext, Quot.sound, Classical.choice) evidovat; vlastní axiomy, nedokončené důkazy a empirické vstupy do konstrukce zakázat.

## 3. Uzávěrka současné etapy (rozhodnutí 2. 1. 2027)

Následující rozdělení odlišuje dokončení již doložených matematických odvození a registrů od následného rozšiřování fyzikálního výzkumu. Referenční certifikovaný stav je [a096cba](https://github.com/ligocky82-wq/aritmeticka-geneze/tree/a096cba639f395ddbee1fa86b0859a9aaec7b256), [běh 53266365904](https://github.com/ligocky82-wq/aritmeticka-geneze/actions/runs/53266365904): 114 nových vět, 331 auditovaných deklarací, žádná zakázaná závislost. Aktuální výsledky M00, M01, M02, M04 a M05 se zachovají v rozsahu jejich doložených odvození.

| Část | Uzavřený či uložený rozsah | Úkol v této etapě |
|---|---|---|
| M00 Společný most | Adresní inverze, fáze, primitivita, úplný modulární návrat; [50 Lean vět](../../Matter.lean) | Uzavřeno. |
| M01 Částice a konstanty | Certifikované racionální odečty jemné struktury, poměru m_e/m_p, geometrické váhy a obousměrný reziduální vztah již v původním korpusu | Rozšiřování modelu, další částice a jednoznačnost projekcí jsou následný výzkum. |
| M02 Atom a elektronový obal | Atomová adresace a kapacitní identita 2n² v původním Book.lean | Další fyzikální odvození valence, pořadí zaplňování a ionizace patří až do následné etapy. |
| M03 Nuklidový registr | [79 Lean vět](../../MatterM03.lean), obecná věta six_family_eq_s, přesná konečná reprodukce | **Uzavřeno 2. 1. 2027**: [běh 53276255810](https://github.com/ligocky82-wq/aritmeticka-geneze/actions/runs/53276255810), zachování F/C/X a kandidátního registru. |
| M04 Rodiny nuklidů | Již prokázaný izobarický a meziizobarický transport, polarita a primitivita jsou v M00 | Zachovat; další rozvoj izotopů, izotonů a izomerů patří do následné etapy. |
| M05 Hmotnostní geometrie | [40 Lean vět](../../MatterM05.lean): Gram, první průchod, polarizace, D3, orientační a časová struktura; doklady v M05.md | Zachovat certifikovaný rozsah; skutečné jaderné hmotnosti, stabilita a další fyzikální výzkum nejsou přijímací podmínkou této etapy. |
| M06 Krystaly a materiály | [30 Lean vět](../../MatterM06.lean), původní readFour, F a Dphase, podmínky FCC a diamantové báze | **Uzavřeno 2. 1. 2027**: [dokumentace M06](M06.md), [běh 53286166540](https://github.com/ligocky82-wq/aritmeticka-geneze/actions/runs/53286166540). Dané geometrické báze. |
| M07 Kandidáti a predikce | [Zmrazený registr M07](M07.md), všechny adresy, ID a externí štítky | **Uzavřeno 2. 1. 2027**: závěrečná dvojí reprodukce po M03/M06, kontrolní součty nezměněny; [běh 53286166540](https://github.com/ligocky82-wq/aritmeticka-geneze/actions/runs/53286166540). |

**Uzávěrka etapy:** M03 → M06 → M07 dokončeny. [Certifikovaná zdrojová revize ed7dba5](https://github.com/ligocky82-wq/aritmeticka-geneze/tree/ed7dba5abeabc4f9cde3dfced64a77d99d9c32c4) a [úspěšný běh Lean 53286166540](https://github.com/ligocky82-wq/aritmeticka-geneze/actions/runs/53286166540): 199 vět M00/M03/M05/M06, 614 auditovaných deklarací hmoty, žádná zakázaná závislost. M01, M02, M04 a M05 zůstávají v dohodnutém současném rozsahu. Další fyzikální výzkum je následná etapa.

Pro M06 se omezuje rozsah na doložené identity: dvojice nulových kanálů readFour, rovinný rozdílový operátor a výběrové podmínky faktorů FCC a diamantové báze. Vstupem jsou dané geometrické báze. Nové odvození typu mřížky, fyzikálního obsazení nebo energetického měřítka je jiné výzkumné zadání.

## 4. Jak evidovat každou shodu

Každá nová věta má stabilní identifikátor, původní referenci (repo/commit/soubor/řádek/jméno), lokální zdroj, použitou mapu, předpoklady, závěr, typ důkazu a navazující fyzikální interpretaci. Samostatně uchovávat stav ověření:

- **D** – přímé použití původní deklarace a důkaz v Lean.
- **I** – dokázaná identita nebo izomorfismus s vyznačenou doménou; uvést inverzi.
- **F** – přesná konečná výpočetní shoda s horizontem, počtem a hashem.
- **M** – modelový odečet či výběr konstrukce; uvést, co ho určuje.
- **E** – empirická shoda, zdroj, datum; samostatný audit.
- **K** – kandidátní adresa; **P** – předem zmrazená testovatelná predikce.

D a I označovat jako dokončené až po zeleném Lean běhu a průchodu auditem. Dokončení matematické identity a empirické validace jsou dvě odlišné položky. Přímá vazba na původní Lean je silnější než podobnost grafu. Shoda 1:1 znamená dokázanou bijekci se zachováním konkrétního operátoru; stejné počty nebo obdobné zobrazení nestačí.

### První konkrétní most

Pro R=3Z−2N, D=N−Z platí přesná inverze Z=R+2D, N=R+3D a A=2R+5D. V kanonické doméně r>0, 0<=j<4r se identita společného dělitele připojí přímo k původnímu [fresh_iff_coprime](https://github.com/ligocky82-wq/TASA-matematika/blob/d35611fbb62a85cb0a04f49052e8b83b9fefb7b8/TASA/GenezeII/Spectrum.lean#L182) a [native_address_birth](https://github.com/ligocky82-wq/TASA-matematika/blob/d35611fbb62a85cb0a04f49052e8b83b9fefb7b8/TASA/GenezeII/Unified.lean#L25).

Čtyřkanálový odečet přímo používá [readFour](https://github.com/ligocky82-wq/TASA-matematika/blob/d35611fbb62a85cb0a04f49052e8b83b9fefb7b8/TASA/GenezeII/Phase.lean#L240). Pro (P,N,P,N) jsou poslední dva odečty nulové; jsou nulové právě při rovnosti dvojic protilehlých složek. To jsou simultánní nulové kanály, zatímco [spectrum_disjoint](https://github.com/ligocky82-wq/TASA-matematika/blob/d35611fbb62a85cb0a04f49052e8b83b9fefb7b8/TASA/GenezeII/Spectrum.lean#L102) popisuje dvě vzájemně disjunktní třídy kořenů. Oba mechanismy patří do Geneze II, musí zůstat typově odlišné.

Přechod beta (Z,N)->(Z+1,N−1) zachovává A a mění R o 5, D o −2; přesun (Z,N)->(Z+6,N+9) zachovává R, mění D o 3 a A o 15. Skalární modulo 60 se propojuje s původním [natural_crt60](https://github.com/ligocky82-wq/TASA-matematika/blob/d35611fbb62a85cb0a04f49052e8b83b9fefb7b8/TASA/GenezeII/Unified.lean#L59). Rozšíření [M00](M00.md) zavádí přesný návrat L=4|R|/gcd(3,|R|), růst 15L a zdvih pro každý nenulový R. Stav certifikace je evidován v GitHub Actions.

## 5. Kandidátní registr a historie

Předchozí konsolidační ZIP obsahuje historii od 25. 12., SHA-256 50fed905e1bf1d2b915b3028e8081c77b67e5fcff416d23c604c6707c5ca6739. [Revize](REVISION-2027-01-01.md) zachovává historické postupy, přehled redundancí a původ fyzikálních výsledků.

[research/matter/core/native_addresses.csv](../../research/matter/core/native_addresses.csv): 5660 aritmetických adres do A=294, z toho 2635 ve snapshotu 2023; k tomu 53 adres průniku extrapolace A=295..309. Úplná konsolidace do A=309 má 5994 adres. [research/matter/audit/candidates.csv](../../research/matter/audit/candidates.csv): 3078 řádků (3025 historických mezer a 53 extrapolací). Mezi nimi jsou dohledané dřívější objevy, odhady a adresy bez úplné aktuální kontroly. Šest extrapolací s empirickými kotvami je výslovně označeno a nepovažuje se za nezávislé prospektivní predikce.

Nové kandidáty ukládat s ID Zxxx-Axxx, j, R, D, původem pravidla, jeho hashem, horizontem, datem zmrazení a druhem navrženého pozorování. Empirické potvrzení či zamítnutí zapisovat výhradně v auditním registru. NUBASE/AME a literatura aktualizují štítek, nikoli konstrukční vzorec.

## 6. Reprodukce a přijímací podmínky

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean MatterAudit.lean
python3 research/matter/check_matter.py
python3 research/matter/core/verify_m00.py
python3 research/matter/core/verify_reduction.py
python3 research/matter/core/verify_m03.py
python3 research/matter/core/verify_m05.py
python3 research/matter/core/verify_m06.py
python3 research/matter/audit/audit_m05.py
python3 research/matter/audit/build_registry.py
git diff --exit-code -- research/matter/core/native_addresses.csv research/matter/audit/candidates.csv
python3 research/matter/audit/build_registry.py --minimal
git diff --exit-code -- research/matter/core/native_addresses.csv research/matter/audit/candidates.csv
```

Stanovené matematické a reprodukční podmínky současné etapy byly splněny. Přípravná větev zachovává historické commity, žádné parametry nejsou odvozovány z referenčního katalogu. Další odborný text může odkazovat na certifikovanou revizi a na jednotlivé typy výsledků.
