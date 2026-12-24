import CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen

/- Codex B · R1595 · Avocetas. La comparación por pendientes se conserva al cambiar el origen en un múltiplo de dos elevado a d cuya imagen se desplaza en un múltiplo de tres elevado a k. -/
namespace CodexBAvocetasElEmpateSeTrasladaSinCambiarDeGanador
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa origen)
open CodexBAvocetasElCocienteDeUnaDiferencia (Razon baja)
open CodexBAvocetasElCosteDePerderSinUnSocioMenor (cancela)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope)
open CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos (Superior)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo)
open CodexBAvocetasLaHipotesisDeRhinParaElCorte (Rhin)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasElDescensoYLaHoraDelPrimerSocio (eje)
open CodexBAvocetasElResiduoDeLaImagenSigueDebajo (corto)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde separa largo grado)
open CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen (orden firme)
open CodexBAvocetasLosPrefijosNecesariosEnUnaEsquina (socio propio)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana decide_rectangulo)
open CodexBAvocetasElResiduoDeLaImagenSigueDebajo (bloque)
open CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen (deshace cantidad empate)

theorem sube (v : 3^k∣3^peso d n*t) (p : Mejor n d k) :
    Mejor (n+2^d*t) d k := by
  obtain ⟨x,e,h⟩ := p
  obtain ⟨c,l⟩ := cantidad v x
  refine ⟨x+2^k*c,by rw [(alzar ..).1,(alzar ..).1,e,l],?_⟩
  rw [(alzar ..).2,(alzar ..).2]
  rcases h with a|⟨a,b⟩
  · exact .inl a
  exact .inr ⟨a,by rw [empate l a];omega⟩

theorem baja_mejor (v : 3^k∣3^peso d n*t) (p : Mejor (n+2^d*t) d k) :
    Mejor n d k := by
  obtain ⟨x,e,h⟩ := p
  obtain ⟨c,l⟩ := cantidad v x
  rw [(alzar ..).1,l] at e
  obtain ⟨z,q,r,w⟩ := deshace e
  refine ⟨z,q,?_⟩
  rw [(alzar ..).2] at h
  rw [←w]
  rcases h with a|⟨a,b⟩
  · exact .inl a
  rw [r,empate l a] at b
  exact .inr ⟨a,by omega⟩

theorem estable (v : 3^k∣3^peso d n*t) :
    Mejor (n+2^d*t) d k ↔ Mejor n d k :=
  ⟨baja_mejor v,sube v⟩

end CodexBAvocetasElEmpateSeTrasladaSinCambiarDeGanador
#print axioms CodexBAvocetasElEmpateSeTrasladaSinCambiarDeGanador.sube
#print axioms CodexBAvocetasElEmpateSeTrasladaSinCambiarDeGanador.baja_mejor
#print axioms CodexBAvocetasElEmpateSeTrasladaSinCambiarDeGanador.estable
