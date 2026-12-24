import CodexBElFrenteConservaCadaClase

/- Codex B · R538. El destino alto en el frente conserva la pareja completa. Su primer trito es dos, el peso es la longitud restante y el compañero se obtiene cambiando el primer trito por uno. -/
namespace CodexBElDestinoAltoRecuerdaAlBajo
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBMenorContraejemplo (Menor)
open CodexBTodaClaseTieneUnaUveDelOcho (dobla)
open CodexBIdentidad (shortcut)
open CodexBElMenorYLasDosCabeceras (Banda menor llegada avanza paso_uno duplica anteriores grande impar banda indice)
open CodexBAgregarUnCeroTrasElPrimerUno (Falla Marca Primera Paso par doble agrega persiste impar_sufijo antes primero debajo)
open CodexBLaHuellaDelMenorEnLosPrefijos (baja alta unos marca)
open CodexBUnaSolaExcepcionEnElCorte (Cubierto Unos excepcion izquierda derecha finita inferior)
open CodexBNingunaExcepcionEnLasPotenciasDeCuatro (relevo)
open CodexBTodoViajeroTocaLaUltimaTerceraParte (cabecera punto frente pertenece en_frente extremo contiene crece sube cubre)
open CodexBElFrenteConservaCadaClase (representa cubierto)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def nivel (y : ℕ) := Nat.log 3 y
def escala (y : ℕ) := 3^nivel y
def bajo (y : ℕ) := y-escala y

theorem escribe (d i : ℕ) : punto d i=2*3^peso d i+iterar d i := by
  have w := (alzar d i 2).1
  rw [mul_comm _ 2,add_comm i, mul_comm _ 2,add_comm (iterar d i)] at w
  exact w

theorem limite (h : i<2^d) : iterar d i<3^peso d i := by
  simpa only [mul_one] using CodexBUnSufijoBinarioEsUnSufijoTernario.tope
    (d:=d) (r:=1) (by rwa [mul_one] : i<2^d*1)

theorem nivel_punto (h : i<2^d) : nivel (punto d i)=peso d i := by
  have t := limite h
  have v : 0<3^peso d i := by positivity
  unfold nivel
  rw [escribe]
  apply (Nat.log_eq_iff (.inr ⟨by decide,by omega⟩)).mpr
  rw [pow_succ]
  omega

theorem base (h : i<2^d) : escala (punto d i)=3^peso d i := by
  rw [escala,nivel_punto h]

theorem pareja (h : i<2^d) : bajo (punto d i) = iterar d (2^d+i) := by
  have g := (alzar d i 1).1
  rw [mul_one,mul_one,add_comm i] at g
  rw [bajo,base h,escribe,g]
  omega

theorem iguales (u : i<2^d) (v : j<2^k) (e : punto d i=punto k j) :
    peso d i=peso k j ∧ iterar d i = iterar k j ∧ iterar d (2^d+i) = iterar k (2^k+j) := by
  have a := (nivel_punto u).symm.trans ((congrArg nivel e).trans (nivel_punto v))
  refine ⟨a,?_,(pareja u).symm.trans ((congrArg bajo e).trans (pareja v))⟩
  rw [escribe,escribe,a] at e
  omega

theorem comprime (d : ℕ) : Paso d ↔
    ∀ y∈frente d, LlegaA1 (bajo y) → LlegaA1 y := by
  constructor
  · intro v y g e
    obtain ⟨i,l,rfl⟩ := en_frente.mp g
    by_cases z : i=0
    · rw [z,CodexBTodoViajeroTocaLaUltimaTerceraParte.cero]
      exact CodexBElMenorYLasDosCabeceras.pequeno (by decide) (by decide)
    rw [pareja l] at e
    exact (avanza _ _).mp (v i (by omega) l ((avanza _ _).mpr e))
  intro v i _ g h
  apply (avanza _ d).mpr
  exact v (punto d i) (pertenece g) (by rw [pareja g];exact (avanza _ d).mp h)

end CodexBElDestinoAltoRecuerdaAlBajo
#print axioms CodexBElDestinoAltoRecuerdaAlBajo.escribe
#print axioms CodexBElDestinoAltoRecuerdaAlBajo.limite
#print axioms CodexBElDestinoAltoRecuerdaAlBajo.nivel_punto
#print axioms CodexBElDestinoAltoRecuerdaAlBajo.base
#print axioms CodexBElDestinoAltoRecuerdaAlBajo.pareja
#print axioms CodexBElDestinoAltoRecuerdaAlBajo.iguales
#print axioms CodexBElDestinoAltoRecuerdaAlBajo.comprime
