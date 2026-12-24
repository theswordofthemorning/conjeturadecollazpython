import CodexBElItinerarioDeLosTritos

/- Codex B · R557. El ascenso y los giros satisfacen la misma ecuación que un tramo inverso. -/
namespace CodexBLaRecursionModularDeLaDireccion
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
open CodexBElItinerarioDeLosTritos (ruta trozos corto positivo camino salida)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def eje (k n : ℕ) := posicionT k n 0

theorem adicional (p : x∈piso w) (i b : ℕ) :
    2^b*hijo x (i+b)≡hijo x i [MOD 3^(w+1)] := by
  have t := vueltas (posicion p i) b
  unfold hijo at *
  rw [add_comm i b, Function.iterate_add_apply]
  exact t

theorem bit (k n b : ℕ) : 2^b*posicionT k n b≡eje k n [MOD 3^(k+1)] := by
  unfold eje
  cases k with
  | zero =>
    rw [posicionT,posicionT]
    simpa only [Nat.zero_add] using adicional (by simp [piso] : 2∈piso 0) 0 b
  | succ k =>
    rw [posicionT,posicionT]
    exact adicional (CodexBUnTritoPorPisoYUnBitFinal.forma k (n/3) (tipo_bit n)).1 (salto n) b

theorem tramo (p : x∈piso w) (i : ℕ) :
    2^(1+i)*hijo x i≡3*x+1 [MOD 3^(w+1)] := by
  rw [pow_add 2 1 i,pow_one,mul_assoc]
  exact ((vueltas (arriba p) i).mul_left 2).trans (impar p)

theorem regla (k n : ℕ) :
    2^(2^(n%3))*eje (k+1) n≡3*eje k (n/3)+2^tipo n [MOD 3^(k+2)] := by
  have t := (tramo (CodexBUnTritoPorPisoYUnBitFinal.forma k (n/3) (tipo_bit n)).1
    (salto n)).mul_left (2^tipo n)
  have e := (bit k (n/3) (tipo n)).mul_left' 3
  rw [←pow_succ'] at e
  rw [←letra n,add_assoc,pow_add 2 (tipo n) _,mul_assoc]
  unfold eje
  rw [posicionT,Nat.add_zero]
  apply t.trans
  rw [mul_add,mul_one,mul_left_comm]
  exact e.add_right _

end CodexBLaRecursionModularDeLaDireccion
#print axioms CodexBLaRecursionModularDeLaDireccion.adicional
#print axioms CodexBLaRecursionModularDeLaDireccion.bit
#print axioms CodexBLaRecursionModularDeLaDireccion.tramo
#print axioms CodexBLaRecursionModularDeLaDireccion.regla
