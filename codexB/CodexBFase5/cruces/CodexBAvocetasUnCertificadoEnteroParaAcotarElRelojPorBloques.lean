import CodexBAvocetasLasFasesDeTodoUnBloqueConDosEnteros

/- Codex B · R2005 · Avocetas. Basta comprobar los cortes de B y una desigualdad de enteros para transferir los descartes de distancias a un horizonte de N por B más uno. -/
namespace CodexBAvocetasUnCertificadoEnteroParaAcotarElRelojPorBloques
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja escala limites)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (diferencia)
open CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil (encadena)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
open CodexBAvocetasTreintaYDosMillonesDePasosDelRival (conjunto)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior bajo resta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R S : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasElMayorInversoSePuedePonerAlPrincipioDelBloque (Malla despues antes enlaza)
open CodexBAvocetasCadaPosicionSeCargaAUnTerminoDistintoDeLaGuia (total mueve gira suma_una)
open CodexBAvocetasLaSumaDeLasInversasPorBloquesCompletosOParciales (positiva_total acotada varias agrupada)
open CodexBAvocetasLasFasesDeTodoUnBloqueConDosEnteros (datos correcto potencias calcula valida)

def bloque (B J N : ℕ) :=
  3*N*(datos B).2<8*(J+6)*(datos B).1

theorem corte (h : bloque B J N) : 3*(N:ℚ)*total B<8*((J:ℚ)+6) := by
  rw [calcula,←mul_div_assoc,div_lt_iff₀ (show (0:ℚ)<(datos B).1 by exact_mod_cast potencias _)]
  unfold bloque at h
  exact_mod_cast h

theorem descarta (a : Descartadas J) (u : J%6=4) (v : Malla B)
    (p : bloque B J N) : ¬Escapa (N*B+1) := by
  rintro ⟨L,j,l,_,b,α,n,w,h⟩
  have e := (agrupada v w (show L≤N*B by omega) h).trans_lt (corte p)
  have t : (j:ℚ)<J+6 := by linarith only [e]
  have r : j<J+6 := by exact_mod_cast t
  exact a j (by omega) b ⟨L,b,α,n,w,h⟩

end CodexBAvocetasUnCertificadoEnteroParaAcotarElRelojPorBloques
#print axioms CodexBAvocetasUnCertificadoEnteroParaAcotarElRelojPorBloques.corte
#print axioms CodexBAvocetasUnCertificadoEnteroParaAcotarElRelojPorBloques.descarta
