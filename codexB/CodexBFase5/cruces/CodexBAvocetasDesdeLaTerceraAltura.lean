import CodexBAvocetasLasPrimerasFasesDelBorde

/- Codex B · R1093 · Avocetas. El contraste directo de las alturas menores muestra que los tres criterios sirven desde altura tres. Sólo hay dos excepciones iniciales en la última columna. -/
namespace CodexBAvocetasDesdeLaTerceraAltura
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas izq der toca)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasLosImparesDelBorde (fila mas)
open CodexBAvocetasTrasladarLasDosReuniones (columna lee cambia borde)
open CodexBAvocetasUnRepresentantePorResiduo (representante reuniones)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}
open CodexBAvocetasLaVueltaDelTresEntrePotenciasDeDos (vuelta vuelve reduce fase)
open CodexBAvocetasElBordeVuelveEnUnMapaFinito (tabla extremo muestra finito repite siguiente)
open CodexBAvocetasLasPrimerasFasesDelBorde (siete ocho nueve)
open CodexBAvocetasUnaColumnaDePesoAlto (unos)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem masTiempo (g : extremo d t=true) (h : t≤s) : extremo d s=true :=
  CodexBAvocetasTransportarLosCuatroRelojes.mas g (by omega)

theorem pequenas (g : 3≤d) (h : d<30) : extremo d 9≠true := by
  have v : ((List.range 30).all fun e=>decide (e<3 ∨ extremo e 9≠true))=true :=
    by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at v
  exact (v d h).resolve_left g.not_gt

theorem siete_desde (g : 3≤d) : extremo d 7≠true := by
  rcases lt_or_ge d 30 with l|l
  · exact fun f=>pequenas g l (masTiempo f (by decide))
  exact siete (by omega)

theorem ocho_desde (g : 3≤d) : extremo d 8=true ↔ d%64=30 := by
  rcases lt_or_ge d 30 with l|l
  · exact iff_of_false (fun f=>pequenas g l (masTiempo f (by decide))) (by omega)
  exact ocho (by omega)

theorem nueve_desde (g : 3≤d) :
    extremo d 9=true ↔ d%128=30 ∨ d%128=78 ∨ d%128=94 := by
  rcases lt_or_ge d 30 with l|l
  · exact iff_of_false (pequenas g l) (by omega)
  exact nueve l

theorem iniciales : extremo 1 5=false ∧ extremo 1 6=true ∧
    extremo 2 3=false ∧ extremo 2 4=true := by decide +kernel

end CodexBAvocetasDesdeLaTerceraAltura
#print axioms CodexBAvocetasDesdeLaTerceraAltura.masTiempo
#print axioms CodexBAvocetasDesdeLaTerceraAltura.pequenas
#print axioms CodexBAvocetasDesdeLaTerceraAltura.siete_desde
#print axioms CodexBAvocetasDesdeLaTerceraAltura.ocho_desde
#print axioms CodexBAvocetasDesdeLaTerceraAltura.nueve_desde
#print axioms CodexBAvocetasDesdeLaTerceraAltura.iniciales
