import CodexBAvocetasUnaProgresionEnteraPorCadaFechaDeCrucePosible

/- Codex B · R1689 · Avocetas. El primer cruce es el primer descenso si el origen alcanza el tamaño indicado. También lo es sin condición de tamaño dentro de un cuadrado de acuerdo. -/
namespace CodexBAvocetasDeCruzarLaPendienteABajarRealmente
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasEmpezarDespuesDelMinimo (Firme)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite siguiente)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza decide_pesos)
open CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido (Primer Corte mirar correcto verifica primero)
open CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado (inferior)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa estricto)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (Rama Orden Faltan Empareja minimo_le bajo monotono limite_peso firmeza ultima)
open CodexBAvocetasElPrimerCruceConjuntoExigeUnPesoExacto (despeja domina previa_sola condicion)
open CodexBAvocetasConstruirLaColaQueEsperaHastaLaFechaElegida (perfil hay_cola tipo)
open CodexBAvocetasMoverElDestinoSinRomperLaReunion (subir salida ramas libre una_vez)
open CodexBAvocetasUnaProgresionEnteraPorCadaFechaDeCrucePosible (Paralelas fabrica posible_iff misma_visita)

def Descenso (d n : ℕ) := iterar d n<n ∧ ∀i<d,n≤ iterar i n

theorem por_tamano (h : Primer d n) (t : 2^d*d≤n) : Descenso d n := by
  have l : 0<d := by
    by_contra! g
    have a := h.2
    simp [show d=0 by omega,peso] at a
  have a := CodexBAvocetasUnTercioPorCadaPasoImpar.tercios h.1
  have b := Nat.mul_lt_mul_of_pos_right h.2 l
  have c := Nat.mul_le_mul_left (3^peso d n) (CodexBAvocetasDosRazones.pocos d n)
  have r := Nat.mul_le_mul_right n (show 3^peso d n+1≤2^d from h.2)
  rw [add_mul,one_mul] at r
  refine ⟨Nat.lt_of_mul_lt_mul_left (a:=2^d) ?_,fun _ v=>inferior h.1 v⟩
  rw [identidad]
  omega

theorem por_acuerdo (h : Primer d n) (p : 1<n)
    (c : CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero.Cuadrado H) (v : d≤H) :
    Descenso d n := by
  obtain ⟨i,l,t⟩ := (CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras.equivalen (c n p) v).mpr
    (show Cruza d n from ⟨d,le_rfl,h.2⟩)
  rcases lt_or_eq_of_le l with u|rfl
  · exact (t.not_ge (inferior h.1 u)).elim
  exact ⟨t,fun _ e=>inferior h.1 e⟩

theorem grande (l : d+h≤m) (u L x t : ℕ) :
    2^(d+h)*(d+h)≤subir d u L x (t+2^h*m) := by
  rw [pow_add,mul_assoc]
  refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_left _ _)
  exact (Nat.mul_le_mul_left _ l).trans
    ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity)))

end CodexBAvocetasDeCruzarLaPendienteABajarRealmente
#print axioms CodexBAvocetasDeCruzarLaPendienteABajarRealmente.por_tamano
#print axioms CodexBAvocetasDeCruzarLaPendienteABajarRealmente.por_acuerdo
#print axioms CodexBAvocetasDeCruzarLaPendienteABajarRealmente.grande
