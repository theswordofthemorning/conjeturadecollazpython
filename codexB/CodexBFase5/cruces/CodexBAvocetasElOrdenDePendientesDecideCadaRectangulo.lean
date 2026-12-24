import CodexBAvocetasLosPrefijosNecesariosEnUnaEsquina

/- Codex B · R1593 · Avocetas. Por encima del borde, la existencia de un encuentro con un menor en un rectángulo equivale a que algún viajero gane en pendiente o empate viniendo de abajo. -/
namespace CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo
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

def Mejor (n d k : ℕ) :=
  ∃x,iterar k x=iterar d n ∧
    (2^k*3^peso d n<2^d*3^peso k x ∨ (2^k*3^peso d n=2^d*3^peso k x ∧ x<n))

def Gana (n D K : ℕ) := ∃d≤D,∃k≤K,Mejor n d k

theorem necesaria (h : borde H<n) (l : d≤H) (t : k≤H) (p : Esquina n d k) :
    Mejor n d k := by
  obtain ⟨x,u,e⟩ := p.1
  have v := orden h t l (socio h t p u e) u.le le_rfl e.symm
  exact ⟨x,e,v.lt_or_eq.imp_right (fun a=>⟨a,u⟩)⟩

theorem suficiente (h : borde H<n) (l : D≤H) (t : K≤H) (v : Gana n D K) :
    Dentro n D K := by
  by_contra a
  obtain ⟨d,u,k,g,x,e,z⟩ := v
  have b : n≤x := le_of_not_gt fun q=>a ⟨d,u,k,g,x,q,e⟩
  have f : Previa d n := fun j r=>propio h l a j (r.trans_le u)
  rcases z with q|⟨_,q⟩
  · exact q.not_ge (orden h (u.trans l) (g.trans t) f le_rfl b e)
  exact q.not_ge b

theorem decide_rectangulo (h : borde H<n) (l : D≤H) (t : K≤H) :
    Dentro n D K ↔ Gana n D K := by
  refine ⟨fun p=>?_,suficiente h l t⟩
  obtain ⟨d,u,k,g,v⟩ := (por_esquinas ..).mp p
  exact ⟨d,u,k,g,necesaria h (u.trans l) (g.trans t) v⟩

end CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo
#print axioms CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo.necesaria
#print axioms CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo.suficiente
#print axioms CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo.decide_rectangulo
