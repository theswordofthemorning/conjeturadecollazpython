import CodexBUnTritoEsUnCaminoReal

/- Codex B · R556. La secuencia de tritos del camino inverso suma el coste exacto. -/
namespace CodexBElItinerarioDeLosTritos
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
open CodexBUnTritoEsUnCaminoReal (vert raiz retorna vivo abre ecuacion recorre)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def ruta : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,v => v%3 + 3*ruta k (retorna v)

theorem trozos (k v : ℕ) :
    ruta (k+1) v%3=v%3 ∧ ruta (k+1) v/3=ruta k (retorna v) := by
  rw [ruta]
  omega

theorem corto (k v : ℕ) : ruta k v<3^k := by
  induction k generalizing v with
  | zero => simp [ruta]
  | succ k ih =>
    have r := ih (retorna v)
    rw [ruta,pow_succ]
    omega

theorem suma (k v : ℕ) :
    coste (k+1) (ruta (k+1) v)=coste k (ruta k (retorna v))+2^(v%3) := by
  rw [coste,(trozos k v).1,(trozos k v).2]

theorem positivo (k : ℕ) (p : 0<v) : 0<retorna^[k] v := by
  induction k generalizing v with
  | zero => exact p
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (vivo p)

theorem camino (k : ℕ) (p : 0<v) :
    Trazo (coste k (ruta k v)) k (vert (retorna^[k] v)) (vert v) := by
  induction k generalizing v with
  | zero => simp [Trazo,coste,iterar,peso]
  | succ k ih =>
    rw [suma,Function.iterate_succ_apply]
    exact junta (ih (vivo p)) (recorre p)

theorem salida (k : ℕ) (p : 0<v) :
    Trazo (1+coste k (ruta k v)) (k+1) (raiz (retorna^[k] v)) (vert v) := by
  rw [Nat.add_comm k 1]
  exact junta (abre (positivo k p)) (camino k p)

end CodexBElItinerarioDeLosTritos
#print axioms CodexBElItinerarioDeLosTritos.trozos
#print axioms CodexBElItinerarioDeLosTritos.corto
#print axioms CodexBElItinerarioDeLosTritos.suma
#print axioms CodexBElItinerarioDeLosTritos.positivo
#print axioms CodexBElItinerarioDeLosTritos.camino
#print axioms CodexBElItinerarioDeLosTritos.salida
