import CodexBElPlazoDelFrenteEsOptimo

/- Codex B · R555. Cada trito da un camino inverso de uno, dos o cuatro pasos y peso uno. -/
namespace CodexBUnTritoEsUnCaminoReal
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open CodexBElMenorYLasDosCabeceras (llegada avanza paso_uno duplica)
open CodexBTodoViajeroTocaLaUltimaTerceraParte (cabecera punto frente pertenece en_frente)
open CodexBElDestinoAltoRecuerdaAlBajo (nivel escala bajo escribe limite)
open CodexBLosPisosDelFrenteTernario (piso tabla forma altura)
open CodexBElFrenteAgotaLosPisos (sitio)
open CodexBDosMandosParaElFrente (boton gira sube_piso)
open CodexBReglasDeLaVueltaYElAscenso (mismo arriba divide unico impar)
open CodexBUnaSolaVueltaPorPiso (en_piso vueltas)
open CodexBCadaCandidataTieneOrigenUnico (centro normal pertenece_centro mismo_centro)
open CodexBDosOCuatroPosicionesPorEntrada (ancho hijo posicion)
open CodexBElPrecioDeLaDireccionEnElFrente (precio fecha cotas completa)
open CodexBUnTritoPorPisoYUnBitFinal (posicionT salto tipo tipo_bit legal paridad hijos)
open CodexBLaTablaCompletaDeDirecciones (unica)
open CodexBElCosteDeUnTritoEsUnoDosOCuatro (coste letra total)
open CodexBTrazo (Trazo junta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def vert (v : ℕ) := 3*v-1
def raiz (v : ℕ) := 2*v-1
def retorna (v : ℕ) :=
  if v%3=0 then 2*(v/3) else if v%3=1 then 4*(v/3)+1 else 16*(v/3)+9

theorem vivo (h : 0<v) : 0<retorna v := by
  unfold retorna
  split_ifs <;> omega

theorem abre (h : 0<v) : Trazo 1 1 (raiz v) (vert v) := by
  simp only [Trazo,iterar,peso,T,raiz,vert]
  split <;> omega

theorem ecuacion (h : 0<v) :
    2^(2^(v%3))*vert v=3*vert (retorna v)+2^tipo v := by
  unfold vert retorna tipo
  have t : v%3=0 ∨ v%3=1 ∨ v%3=2 := by omega
  rcases t with t|t|t <;> rw [t] <;> norm_num <;> omega

theorem recorre (h : 0<v) :
    Trazo (2^(v%3)) 1 (vert (retorna v)) (vert v) := by
  have t : v%3=0 ∨ v%3=1 ∨ v%3=2 := by omega
  rcases t with t|t|t <;> rw [t] <;>
    norm_num [Trazo,iterar,peso,vert,retorna,t] <;>
    unfold T <;> split_ifs <;> omega

theorem conserva (h : 0<v) : Identicos (vert (retorna v)) (vert v) := by
  exact shortcut _ _ |>.mpr ⟨2^(v%3),0,by rw [(recorre h).1,iterar]⟩

end CodexBUnTritoEsUnCaminoReal
#print axioms CodexBUnTritoEsUnCaminoReal.vivo
#print axioms CodexBUnTritoEsUnCaminoReal.abre
#print axioms CodexBUnTritoEsUnCaminoReal.ecuacion
#print axioms CodexBUnTritoEsUnCaminoReal.recorre
#print axioms CodexBUnTritoEsUnCaminoReal.conserva
