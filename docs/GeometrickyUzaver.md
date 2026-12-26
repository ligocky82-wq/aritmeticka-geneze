# UDG – geometrický návratový uzávěr H

Marek Ligocký, 26. 12. 2026. Doplněk ke Knize II v3.2, §§ 5.3–5.7, 6.6, 7.5–7.6, 9.11–9.12, 18.3 a 19.7–19.9. Původní výpočet a matematická definice H zůstávají beze změny. Tato kontrola sleduje původ jednotlivých členů, nikoli novou kalibraci fyzikálních hodnot.

## 1. Původ normy z úplné události

Nechť T(a,b)=(a+2b,a+b), P=T² a počáteční stav (1,0). Z P vznikne blok směrových transportů B_i podle §5.3 a plaquetta C_ij=B_i B_j B_i⁻¹ B_j⁻¹. N=C_ij−I_4. V kanonické bázi platí tr(N)=0, ||N||_F²=4896 pro všech šest orientací.

Fázový posun S je třícyklická permutace z §6.6. Jednotková událost z §9.12 je U=C_ij⊗S. Její reziduum se přesně rozkládá:

U−I_12=N⊗S+I_4⊗(S−I_3).

Frobeniův křížový člen je nulový, protože ⟨N,I_4⟩=tr(N)=0. První norma v součtu čtverců je 3·4896=14688 a druhá 4·6=24. Úplná norma je tedy 14712, nikoli 14688. Hodnota 24 souhlasí s y₁y₂=2·12, Pellovým korelátorem §19.5. Všech šest orientací dává 14712 v obou nenulových fázových řezech; skutečná jednotková událost má posun S, S² je další diagnostický řez.

Obnovené měřítko je přesně (14712−24)/(3·12)=408. Kdyby se čistě geometrický a úplný registr zaměnily, vzniklo by místo 408 číslo 408+2/3. Tato odchylka je záměnou odečtů, nikoli numerickou aproximací.

## 2. Původ normalizací

Kořenový oběh modulo 10 se poprvé vrátí po 12 krocích. Dvojtik má šest stavů a jeho orientovaný kvadratický odečet má tři fáze.

Kniha II §6.6 již definuje F: 12 → 3 seskupením indexů modulo 3 a dokazuje FFᵀ=4I₃. Normalizovaný rovnoměrný zpětný zdvih je proto Fᵀ/4, tedy násobek transpozice vynucený požadavkem FFᵀ/4=I₃. Počet 4 je zároveň délkou vlákna a souhlasí s 2k. Tím je doložen existující operátorový původ normalizace v h₂. Přiřazení konkrétního rezidua právě tomuto zdvihu zůstává pravidlem jemného odečtu.

Produkt tří třípolohových os má 27 adres. Rovnoměrné rozdělení jedné hodnoty mezi všech 27 adres vytváří normalizaci 1/27; to je normalizace úplného okolí v §19.9. Její součin s měřítkem g=408 dává jmenovatel 11016.

## 3. Předchůdce a znaménka

Bezprostřední předchozí stav (239,169) před stavem (577,408) je sedmý kořenový krok. Identita x=g+169 je přímo rekurence. Znaménko σ=det((239,169),(577,408))=−1 a skok kvadratické normy Q(239,169)−Q(577,408)=−2=2σ reprodukují dvě záporné koncové položky. Jejich znaménka tedy lze číst přímo z orientace Pellova kroku.

## 4. Výsledek společného odečtu

Jako přepis dřívější definice §19.9, nikoli nový předpis, použijeme

H = N_okolí + g/x + y_předchůdce/(N_vlákna·x) + σ/x + ΔQ/(N_okolí·g).

Pro N_okolí=27, N_vlákna=4, g=408 a x=577 je H=22070756/794529. Hrubý člen A=1+g/3=137 dává α⁻¹=3024488101/22070756. Matice, fáze, determinant, znaménka a normalizační faktory mají reprodukovatelný celočíselný původ. Definice 19.12 však stále určuje, že se právě těchto pět odečtů sečte v tomto tvaru; samotná totožnost FFᵀ=4I neurčuje jedinečný fyzikální skalární odečet. Nový výsledek odstraňuje nezávislost dílčích normalizačních konstant, nikoli volbu celé pozorovatelné.

Lean 4.19.0: samostatný soubor UDG_GeometrickyUzaver.lean a protokol Lean-geometricky-uzaver.txt. Žádné Mathlib, reálné číslo ani fyzikální měření. Obecná identita čtyř rovnoměrných podílů používá standardní logickou větu propext, nikoli dodatečný axiom UDG; konečné aritmetické certifikáty jsou bez axiomů. Spuštění: `lean UDG_GeometrickyUzaver.lean`.
