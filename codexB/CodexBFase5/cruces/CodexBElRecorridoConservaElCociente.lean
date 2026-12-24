import CodexBMismosTritosMismaCelda

/- Codex B · R560. Tras cada camino el prefijo binario es el cociente ternario del destino. -/
namespace CodexBElRecorridoConservaElCociente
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
open CodexBLaRecursionModularDeLaDireccion (eje bit regla)
open CodexBElMapaLeeElCaminoInverso (cancela coordenada cola semilla prepara direccion lee)
open CodexBMismosTritosMismaCelda (isometria recorte sitio_eje)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem division (x d : ℕ) :
    iterar d x/3^peso d x=x/2^d ∧ iterar d x%3^peso d x = iterar d (x%2^d) := by
  have t := alzar d (x%2^d) (x/2^d)
  rw [Nat.mod_add_div] at t
  have h := limite (Nat.mod_lt x (by positivity : 0<2^d))
  rw [t.1,t.2,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt h,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,zero_add]
  exact ⟨rfl,rfl⟩

theorem franja (t : Trazo d w x y) (p : y∈piso w) :
    x/2^d=2 ∧ 2*2^d≤x ∧ x<3*2^d := by
  obtain ⟨l,h,_⟩ := forma p
  have r := (division x d).1
  rw [t.1,t.2] at r
  have g : x/2^d=2 := by
    rw [←r]
    exact Nat.div_eq_of_lt_le l h
  exact ⟨g,(Nat.le_div_iff_mul_le (by positivity : 0<2^d)).mp (le_of_eq g.symm),
    (Nat.div_lt_iff_lt_mul (by positivity : 0<2^d)).mp (by omega)⟩

theorem sufijo (t : Trazo d w x y) (p : y∈piso w) :
    cabecera d (x%2^d)=x ∧ punto d (x%2^d)=y := by
  have r := Nat.mod_add_div x (2^d)
  rw [(franja t p).1,mul_comm,add_comm] at r
  exact ⟨r,by rw [punto,show cabecera d (x%2^d)=x from r,t.1]⟩

theorem todas (t : Trazo d w x y) (a : ℕ) :
    Trazo d w (a*2^d+x%2^d) (a*3^w+y%3^w) := by
  have i := alzar d (x%2^d) a
  have j := (alzar d (x%2^d) (x/2^d)).2
  rw [Nat.mod_add_div,t.2] at j
  have e := (division x d).2
  rw [t.1,t.2] at e
  rw [←j,←e,mul_comm (2^d),add_comm _ (a*2^d),mul_comm (3^w),add_comm _ (a*3^w)] at i
  exact i

end CodexBElRecorridoConservaElCociente
#print axioms CodexBElRecorridoConservaElCociente.division
#print axioms CodexBElRecorridoConservaElCociente.franja
#print axioms CodexBElRecorridoConservaElCociente.sufijo
#print axioms CodexBElRecorridoConservaElCociente.todas
