import CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo

/- Codex B · R1597 · Avocetas. Ser esquina es verificable por las respuestas de los subrectángulos. Por ello cada esquina de la ventana se conserva con el período del rectángulo. -/
namespace CodexBAvocetasLasEsquinasSeRepitenDesdeElBorde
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
open CodexBAvocetasElEmpateSeTrasladaSinCambiarDeGanador (estable)
open CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo (periodo desde)

theorem minima : Esquina n d k ↔
    Dentro n d k ∧ ∀i≤d,∀j≤k,Dentro n i j → i=d ∧ j=k := by
  constructor
  · intro h
    refine ⟨⟨d,le_rfl,k,le_rfl,h.1⟩,?_⟩
    rintro i a j b ⟨r,t,s,u,v⟩
    obtain ⟨x,y⟩ := h.2 r (t.trans a) s (u.trans b) v
    omega
  rintro ⟨⟨i,a,j,b,v⟩,h⟩
  have e := h i a j b ⟨i,le_rfl,j,le_rfl,v⟩
  refine ⟨by rwa [e.1,e.2] at v,fun r u s t x=>h r u s t ⟨r,le_rfl,s,le_rfl,x⟩⟩

theorem esquina (h : borde H<n) (u : D≤H) (v : K≤H) (l : d≤D) (t : k≤K) (q : ℕ) :
    Esquina (n+periodo D K*q) d k ↔ Esquina n d k := by
  rw [minima,minima,desde h u v l t q]
  refine and_congr_right fun _=>?_
  constructor
  · intro a i b j c r
    exact a i b j c ((desde h u v (b.trans l) (c.trans t) q).mpr r)
  intro a i b j c r
  exact a i b j c ((desde h u v (b.trans l) (c.trans t) q).mp r)

end CodexBAvocetasLasEsquinasSeRepitenDesdeElBorde
#print axioms CodexBAvocetasLasEsquinasSeRepitenDesdeElBorde.minima
#print axioms CodexBAvocetasLasEsquinasSeRepitenDesdeElBorde.esquina
