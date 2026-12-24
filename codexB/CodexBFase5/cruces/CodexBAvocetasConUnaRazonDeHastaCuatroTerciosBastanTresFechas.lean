import CodexBAvocetasElUmbralExactoDeLaFaseParaCruzarEnPareja

/- Codex B · R1692 · Avocetas. Las pausas del peso mínimo producen fechas posibles con huecos de a lo sumo tres si la pendiente más alta no supera cuatro tercios de la otra. -/
namespace CodexBAvocetasConUnaRazonDeHastaCuatroTerciosBastanTresFechas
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
open CodexBAvocetasDeCruzarLaPendienteABajarRealmente (Descenso por_tamano por_acuerdo grande)
open CodexBAvocetasProgresionesConDosPrimerosDescensosEnElMismoDestino (Bajan finales)
open CodexBAvocetasElUmbralExactoDeLaFaseParaCruzarEnPareja (comparacion razon tope)

def Cercanas (d u k v : ℕ) := 3*(2^k*3^u)≤4*(2^d*3^v)

theorem tras_pausa (c : Cercanas d u k v) (s : v≤minimo (k+i)) (p : Pausa (k+i)) :
    Faltan d u k v (i+1) := by
  apply razon.mpr
  rw [←add_assoc k i 1,show minimo (k+i+1)=minimo (k+i) from p,pow_succ]
  refine ⟨s,?_⟩
  have a := Nat.mul_lt_mul_of_pos_left (estricto (k+i)) (by positivity : 0<2^k*3^u)
  calc
    _ < (2^k*3^u)*(3*2^(k+i)) := a
    _ = 3*(2^k*3^u)*2^(k+i) := by ring
    _ ≤ 4*(2^d*3^v)*2^(k+i) := Nat.mul_le_mul_right _ c
    _ = _ := by ring

theorem tres_fechas (c : Cercanas d u k v) (s : v≤minimo (k+i)) :
    ∃j,i<j ∧ j≤ i+3 ∧ Faltan d u k v j := by
  obtain ⟨j,l,r,p⟩ : ∃j,i≤j ∧ j≤ i+2 ∧ Pausa (k+j) := by
    rcases CodexBAvocetasElRitmoDeLasSegundasClases.aparece (k+i) with a|a|a
    · exact ⟨i,le_rfl,by omega,a⟩
    · exact ⟨i+1,by omega,by omega,by rw [←add_assoc];exact a⟩
    exact ⟨i+2,by omega,by omega,by rw [←add_assoc];exact a⟩
  exact ⟨j+1,by omega,by omega,tras_pausa c (s.trans (monotono (by omega))) p⟩

theorem tarde (v k : ℕ) : v≤minimo (k+2*v) := by
  have g : 3^v≤2^(k+2*v) := by
    rw [pow_add,pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 3≤2^2) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  exact (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (g.trans (piso _))

end CodexBAvocetasConUnaRazonDeHastaCuatroTerciosBastanTresFechas
#print axioms CodexBAvocetasConUnaRazonDeHastaCuatroTerciosBastanTresFechas.tras_pausa
#print axioms CodexBAvocetasConUnaRazonDeHastaCuatroTerciosBastanTresFechas.tres_fechas
#print axioms CodexBAvocetasConUnaRazonDeHastaCuatroTerciosBastanTresFechas.tarde
