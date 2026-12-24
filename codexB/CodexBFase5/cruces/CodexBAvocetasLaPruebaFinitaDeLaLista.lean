import CodexBAvocetasUnSoloBarridoParaLasFirmas

/- Codex B · R1193 · Avocetas. El algoritmo deduplica las preguntas y decide todas las citas de la lista a plazo fijo. Con plazo libre equivale al tablero sin huecos de la misma altura. -/
namespace CodexBAvocetasLaPruebaFinitaDeLaLista
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista estreno testigo)
open CodexBAvocetasLaListaExactaDeSalidas (Piso criterio escalon)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLaSumaSegunElPesoBinario (solo indice valor suma)
open CodexBAvocetasElPesoDeUnaFirmaDificil (candidatos factor cota)
open CodexBAvocetasCuantasParejasHayEnLaLista (nuevas preguntas cuenta cubre)
open CodexBAvocetasCuantasParejasHayEnLaLista (firma exacta)
open CodexBAvocetasDiecinueveVeinteavos (cota_total)
open CodexBAvocetasLasFirmasNuevasQueResisten (primera_impar)
open CodexBAvocetasElBitQueSeAnade (nulo)
open CodexBAvocetasCincoNivelesDeMargen (eleva)
open CodexBAvocetasCertificado (toca lectura)
open CodexBAvocetasDecision (tablero)
open CodexBAvocetasUnSoloBarridoParaLasFirmas (criba control)

def lista (d : ℕ) := (range (d+1)).biUnion criba

def falla (q : ℕ) (s : ℕ × ℕ) := !toca q (s.2+3^s.1*2) (s.2+3^s.1*3)

def comprueba (d q : ℕ) :=
  decide (((lista d).filter (fun s=>falla q s=true)).card=0)

theorem coincide (d : ℕ) : lista d=preguntas d := by
  have h : criba=nuevas := funext control
  rw [lista,h,preguntas]

theorem cantidad (d : ℕ) : (lista d).card^20≤3^20*2^(19*d) := by
  rw [coincide]
  exact cota_total d

theorem exacto (d q : ℕ) : comprueba d q=true ↔ Lista d q := by
  rw [comprueba,coincide,decide_eq_true_eq,card_eq_zero,filter_eq_empty_iff,cubre]
  simp only [falla,Bool.not_eq_true',Bool.not_eq_false,lectura,Salida]

theorem tablero_lista (d : ℕ) :
    (∃q, tablero 0 1 0 d q=true) ↔ ∃q, comprueba d q=true := by
  simp only [exacto,criterio]

theorem cubierto (h : comprueba d q=true) (p : 0<n) (l : n<2^(d+1)) :
    ∃j, 2*j≤162+(d-7)*(32*q+17*(d+8)) ∧ iterar j n=1 :=
  CodexBAvocetasElPlazoDeLaListaDeFirmas.camino ((exacto ..).mp h) p l

theorem global :
    IgualdadIdentitaria.Collatz ↔ ∀H, ∃d≥H, ∃q, comprueba d q=true := by
  simp only [exacto]
  exact CodexBAvocetasLaListaExactaDeSalidas.global

end CodexBAvocetasLaPruebaFinitaDeLaLista
#print axioms CodexBAvocetasLaPruebaFinitaDeLaLista.coincide
#print axioms CodexBAvocetasLaPruebaFinitaDeLaLista.cantidad
#print axioms CodexBAvocetasLaPruebaFinitaDeLaLista.exacto
#print axioms CodexBAvocetasLaPruebaFinitaDeLaLista.tablero_lista
#print axioms CodexBAvocetasLaPruebaFinitaDeLaLista.cubierto
#print axioms CodexBAvocetasLaPruebaFinitaDeLaLista.global
