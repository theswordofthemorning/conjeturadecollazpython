import CodexBLaProyeccionConservaLosDosMovimientos

/- Codex B · R564. Los tres levantamientos conservan ambos movimientos. La copia central intercambia sus bits. -/
namespace CodexBLasTresCopiasYElCambioDeBit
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
open CodexBLaProyeccionConservaLosDosMovimientos (giro ascenso)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def copia (w x j : ℕ) := x+(4+j)*3^w

theorem triple (p : x∈piso (k+1)) (r : j<3) :
    copia (k+1) x j∈piso (k+2) ∧ centro (k+1) (copia (k+1) x j)=x ∧
    copia (k+1) x j%2=(x+j)%2 := by
  obtain ⟨l,h,t⟩ := forma p
  have g : copia (k+1) x j≡x [MOD 3^(k+1)] := Nat.add_mul_mod_self_right _ _ _
  have f : copia (k+1) x j%3=x%3 := Nat.ModEq.of_dvd
    (show 3∣3^(k+1) from by rw [pow_succ];exact Nat.dvd_mul_left _ _) g
  refine ⟨?_,unico (pertenece_centro (by omega : copia (k+1) x j%3≠0) _) p
    ((normal _ _).trans g),?_⟩
  · rw [sitio,pow_succ 3 (k+1),f]
    unfold copia
    interval_cases j <;> omega
  · have a : 3^(k+1)%2=1 := by rw [Nat.pow_mod];norm_num
    unfold copia
    interval_cases j <;> omega

theorem tres (p : x∈piso (k+1)) (q : y∈piso (k+2)) :
    centro (k+1) y=x ↔ ∃ j<3, copia (k+1) x j=y := by
  constructor
  · rintro rfl
    have a := Nat.mod_add_div y (3^(k+1))
    obtain ⟨l,h,_⟩ := forma q
    rw [pow_succ 3 (k+1)] at l h
    have d : 6≤y/3^(k+1) ∧ y/3^(k+1)<9 := by
      rw [Nat.le_div_iff_mul_le (by positivity),Nat.div_lt_iff_lt_mul (by positivity)]
      omega
    refine ⟨y/3^(k+1)-6,by omega,?_⟩
    unfold copia centro
    rw [show 4+(y/3^(k+1)-6)=y/3^(k+1)-2 by omega,Nat.sub_mul]
    have v := Nat.mul_le_mul_right (3^(k+1)) (show 2≤y/3^(k+1) by omega)
    rw [mul_comm (3^(k+1))] at a
    omega
  · rintro ⟨j,h,rfl⟩
    exact (triple p h).2.1

theorem seleccion (x : ℕ) (h : b<2) :
    boton b x = if x%2=b then gira x else sube_piso x := by
  unfold gira sube_piso
  interval_cases b <;> split_ifs <;> first | rfl | omega

theorem mandos (p : x∈piso (k+1)) (r : j<3) (v : b<2) :
    let y := copia (k+1) x j
    centro (nivel (boton b y)-1) (boton b y)=boton ((b+j)%2) x := by
  dsimp only
  obtain ⟨q,a,f⟩ := triple p r
  rw [seleccion _ v,seleccion _ (Nat.mod_lt _ (by decide : 0<2))]
  by_cases e : copia (k+1) x j%2=b
  · rw [ite_eq_left e,ite_eq_left (by omega : x%2=(b+j)%2),altura (mismo q)]
    exact (giro q (Nat.le_succ _)).trans (congrArg gira a)
  rw [ite_eq_right e,ite_eq_right (by omega : x%2≠(b+j)%2),altura (arriba q)]
  exact (ascenso q (Nat.le_succ _)).trans (congrArg sube_piso a)

end CodexBLasTresCopiasYElCambioDeBit
#print axioms CodexBLasTresCopiasYElCambioDeBit.triple
#print axioms CodexBLasTresCopiasYElCambioDeBit.tres
#print axioms CodexBLasTresCopiasYElCambioDeBit.seleccion
#print axioms CodexBLasTresCopiasYElCambioDeBit.mandos
