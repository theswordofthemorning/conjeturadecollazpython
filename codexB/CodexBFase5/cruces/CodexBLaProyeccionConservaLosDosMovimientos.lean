import CodexBBorrarTritosAltosDelPlano

/- Codex B · R563. Al olvidar pisos se conservan los giros y los ascensos como operaciones geométricas. -/
namespace CodexBLaProyeccionConservaLosDosMovimientos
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
open CodexBElRecorridoConservaElCociente (division franja sufijo todas)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem giro (p : x∈piso m) (h : k≤m) :
    centro k (gira x)=gira (centro k x) := by
  have t := pertenece_centro (forma p).2.2 k
  have e := Nat.ModEq.of_dvd (pow_dvd_pow 3 h) (divide p)
  apply unico (pertenece_centro (forma (mismo p)).2.2 k) (mismo t)
  apply cancela (b:=1)
  rw [pow_one]
  exact ((normal k _).mul_left 2).trans (e.trans (((divide t).trans (normal k x)).symm))

theorem ascenso (p : x∈piso m) (h : k≤m) :
    centro (k+1) (sube_piso x)=sube_piso (centro k x) := by
  have t := pertenece_centro (forma p).2.2 k
  have e := Nat.ModEq.of_dvd (pow_dvd_pow 3 (Nat.succ_le_succ h)) (impar p)
  have g := (normal k x).mul_left' 3
  rw [←pow_succ'] at g
  apply unico (pertenece_centro (forma (arriba p)).2.2 (k+1)) (arriba t)
  apply cancela (b:=1)
  rw [pow_one]
  exact ((normal _ _).mul_left 2).trans (e.trans (((impar t).trans (g.add_right 1)).symm))

theorem bloque (p : x∈piso m) (h : k≤m) (i : ℕ) :
    centro (k+1) (hijo x i)=hijo (centro k x) i := by
  induction i with
  | zero => exact ascenso p h
  | succ i ih =>
    rw [CodexBDosOCuatroPosicionesPorEntrada.sigue,giro (posicion p i)
      (Nat.succ_le_succ h),ih,CodexBDosOCuatroPosicionesPorEntrada.sigue]

theorem proyeccion (k : ℕ) (x : ℕ) : centro (k+1) x%3=x%3 := by
  exact Nat.ModEq.of_dvd (show 3∣3^(k+1) from by rw [pow_succ];exact Nat.dvd_mul_left _ _)
    (normal _ _)

theorem anchura (k x : ℕ) : ancho (centro (k+1) x)=ancho x := by
  unfold ancho
  rw [proyeccion]

end CodexBLaProyeccionConservaLosDosMovimientos
#print axioms CodexBLaProyeccionConservaLosDosMovimientos.giro
#print axioms CodexBLaProyeccionConservaLosDosMovimientos.ascenso
#print axioms CodexBLaProyeccionConservaLosDosMovimientos.bloque
#print axioms CodexBLaProyeccionConservaLosDosMovimientos.proyeccion
#print axioms CodexBLaProyeccionConservaLosDosMovimientos.anchura
