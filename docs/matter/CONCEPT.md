# Aritmetická geneze hmoty – koncepce Lean

**Autor výzkumu: Marek Ligocký · revize 1. 1. 2027**

Rozšíření existujícího repozitáře, nikoli nová soustava axiomů. Jeden kořen, hierarchie odvození a registr kandidátů. Nové větve se připojují k původním typům, definicím a větám a dokumentují společnou konstrukci, změnu notace nebo nový aspekt. Dosavadní vydání v0.1.0 zůstává nezměněno.

## 1. Referenční korpus

- [Zmrazená Geneze II v TASA-matematika](https://github.com/ligocky82-wq/TASA-matematika/tree/d35611fbb62a85cb0a04f49052e8b83b9fefb7b8), commit d35611fbb62a85cb0a04f49052e8b83b9fefb7b8.
- [Existující samostatná aritmetická geneze včetně fyzikálních odečtů](https://github.com/ligocky82-wq/aritmeticka-geneze/tree/dcba4689c2de42b1cced44184bc3838cd1081889), commit dcba4689c2de42b1cced44184bc3838cd1081889.
- [Původ zdrojů](../../PROVENANCE.md) a původní deklarační index.
- [Ishango](https://github.com/ligocky82-wq/ishango-pell): historická modulární větev; rekonstrukci skalárního návratu A oddělit od návratu celé Pellovy matice.
- [BRIDGES.tsv](BRIDGES.tsv): 19 dohledaných párů zdrojové a lokální deklarace, včetně commitů, řádků a role. Rozšíření M00 přidává samostatné odkazy na Ishango a přesné podmínky návratu. Přímý odkaz na upstream a volání již integrované deklarace má přednost před druhou implementací. Původní jmenné prostory zůstávají z důvodu provenance, audit TASA není konstrukčním vstupem.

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

## 3. Sekce a pořadí prací

| Část | Obsah a zdroj | Příští výstup |
|---|---|---|
| M00 Společný most | Root, X/Y/Z, Geneze II; adresní inverze, fáze, primitivita, moduly | Matter.lean, BRIDGES.tsv, MatterAudit.lean. Doplněn návrh univerzálních důkazů minimality periody, zdvihu i pro R<0, R=0, úplné primitivity a přenosu fáze; viz [M00](M00.md). Přijímací běh Lean a tranzitivního auditu je další krok. |
| M01 Částice a konstanty | Stávající GeometricClosure, MassRatio, ResidualTransfer; 14712=14688+24, alfa, poměr m_e/m_p | Důkaz algebraické redukce H; odvodit jedinečný výběr pěti odečtů a projekce, orientační rozdíl neutronu, mion. |
| M02 Atom a elektronový obal | Book Chapter14/15, h(Z), 2n² | Odvození obsazení, valence a ionizace ze stavů místo empirického seznamu bloků; geometrický identifikátor nezaměňovat s výběrem existence. |
| M03 Nuklidový registr | Slova, všech šest pořadí obrazů, F/C/X, redukce na interval R | Viz [M03](M03.md): obecný kombinatorický argument 6→2→1 podle konjugace, reverze a celočíselných prefixů; první průchod tří rovin přesně vymezuje interval. Lean lemmata připravena, úplný jazykový důkaz ještě převést do Lean. [M05](M05.md) odvozuje první průchod jako nulový Gramův samopřekryv; vyšší zdvihy mají kladný příspěvek. |
| M04 Rodiny nuklidů | Geneze II: birth, phase, inheritance, finite_asymmetry; společná adresace | Izobary A, izotopy Z, izotony N, izomery s dodatkovým stavem; přesná korespondence operátorů a metrik pater; srovnat skutečně měřené počty odděleně. |
| M05 Hmotnosti, vazby, rozpady | Kniha II/III; Gram, D3, beta, parita | [M05](M05.md): přesný Gramův samopřekryv a rozdílová norma. Odvodit přesný převod geometrie na hmotnost/energii a nesymetrický člen; příklad Si, Mo; odvodit neutronovou relativní hmotnost, testovat na nezávislých izobarách. |
| M06 Krystaly a materiály | Dvě simultánní nuly readFour, D3 a původní symetrické transporty | Odvodit obsazení/bázi, pak amplitudu a vyhasínání. FCC Ag a diamant Si jako referenční geometrie, dále předem určené testy. |
| M07 Kandidáti a predikce | Stabilní ID a čas zmrazení, průsečíky nezávislých či souvisejících konstrukčních cest | Oddělit prokazatelně nové prospektivní předpovědi od kandidátních adres a retrospektivních shod; předem uvést testovatelnou veličinu. |

M00 a M03 mají přednost; M04 využívá tutéž adresu. M01 a M05 řeší hmotnostní měřítko a stabilitu. M02 a M06 postupují ze zredukovaných předchozích částí. M07 se průběžně doplňuje bez zásahu do generátoru.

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
python3 research/matter/audit/audit_m05.py
python3 research/matter/audit/build_registry.py
git diff --exit-code -- research/matter/core/native_addresses.csv research/matter/audit/candidates.csv
python3 research/matter/audit/build_registry.py --minimal
git diff --exit-code -- research/matter/core/native_addresses.csv research/matter/audit/candidates.csv
```

Přípravná větev obsahuje první Lean důkazy, nikoli prohlášení o dokončené certifikaci celého fyzikálního registru. Stav Lean se ověří v GitHub Actions. Neměnit historický commit, neodvozovat parametry z katalogu, nepřidávat kompenzační člen jen za účelem lepšího výsledku. Po splnění podmínek se připraví nová verze souhrnného důkazového korpusu a odborného textu.
