# Původ a výběr zdrojů / Provenance

* [TASA-matematika, d35611fbb62a85cb0a04f49052e8b83b9fefb7b8](https://github.com/ligocky82-wq/TASA-matematika/tree/d35611fbb62a85cb0a04f49052e8b83b9fefb7b8), MIT, Marek Ligocký. Sources.tsv identifies each input path, retained original lines, full original SHA-256 and original combined draft offset (use Declarations.tsv for current file and line). Strip ag/ to obtain the repository path except for UDG_Lean/. The upstream repository remains independent.
* Kniha II v3.2, Marek Ligocký. UDG_Lean_audit_Kniha_II_kapitoly_1_az_15_v0.5.zip, chapters 1, 3–12 and 14–15. Historical data (2) and the reporting protocol (13) are outside the arithmetic construction. The declared atom state is an input to an integer map. The seven-period interpretation is not deduced from the orbit.
* UDG_GeometrickyUzaver.lean, UDG_HmotnostniPomer.lean, GeometrickyUzaver.md and Geneze_rastr.png provided by Marek Ligocký. The last two items are documentation. The diagram is not an input to Lean. Source hashes appear below. The supplied MIT notice covers the software. Attribution of the supplied supporting materials remains with the author.

## Úpravy

Původní importy a výpisy axiomů nahradil jeden import Mathlib a šest navazujících importů, lokální sekce a společný audit. Zdrojová jména TASA a TASAAppendixX zůstávají kvůli dohledatelnosti. Části X pracující s formálními řadami a polynomy jsou zachovány i ze souborů s názvem Analytic. Věty vyžadující komplexní realizaci, analytické limity, logaritmické váhy, L-řady a porovnání s nulami zeta se neimportují. Z Geneze II jsou zahrnuty všechny zdroje devíti nativních vrstev a tři diskrétní výroky ze souboru AnalyticConfrontation. Starší soubor NativeInheritance obsahuje jmenný prostor Inheritance.

Jednotný výpočet modelů používá celočíselný stav TASA.GenezeII.Phase.state nad GenesisRoot.step. Rovnost s historickou orbitou a registrem Knihy II je přímo předmětem důkazu. Oba certifikáty sdílejí transporty, komutátory, g i dvojici num a den. Původní výraz pro hN a hD zůstává jako kontrolní identita five_terms. Vstupy měření byly přesunuty do samostatného validačního souboru.

## Input SHA-256
    3a226e4d4fae84362b5811fdbd1b0cfd7fa4d2f9ecc17d55a852736733503dc0  models/Geneze_rastr.png
    caabaf032806cf44b5a6ee65135e6dffb74ade699ad7d19416e1860f7e7f5fee  models/GeometrickyUzaver.md
    1f9531ec429e09d6cda2d1f960dbcdd695a301498fc368aaa5ca2a9214214693  models/UDG_GeometrickyUzaver.lean
    f733f70614c4ee652bd04d147077d93dc6db476eff1b277a90762a36aacbf80f  models/UDG_HmotnostniPomer.lean
    5d79cfc20d5150439fb0b7904adcd738423f97d18200c999e54c5c3669666d91  models/UDG_Lean_audit_Kniha_II_kapitoly_1_az_15_v0.5.zip
    af757f1b45b68202f82cb94161d05d3402a2447e5cc69d6b3e817fa3f9184f34  UDG_Kniha_II_diskretni_algebra_a_hmota_v3.2 (1).pdf

The integrated version also proves the residual identity and transfer, cross-checks the Chapter 05 commutator, and tests the 36 matrix entries. The last tactic separator of Book.lean Dgeom_action is simplified to address a linter warning. Audit.lean enumerates theorem, safe definition, constructor, inductive, recursor and opaque roots from the seven modules. Compiler-generated axiom entries are not used as roots. No axiom is suppressed from the reachable closure. The only admitted standard axioms are propext, Classical.choice and Quot.sound. check.py independently rejects source axioms, sorry, admit, native_decide and the named measurement inputs.
