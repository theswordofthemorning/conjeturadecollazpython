import CodexBElPrecioDeLaDireccionEnElFrente

/- Codex B · R550. La dirección de un punto del piso k+1 se puede escribir con k tritos y un bit. Se conserva el bit final en la paridad del desfase. -/
namespace CodexBUnTritoPorPisoYUnBitFinal
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open CodexBElMenorYLasDosCabeceras (llegada avanza paso_uno duplica)
open CodexBAgregarUnCeroTrasElPrimerUno (Falla Marca Primera Paso)
open CodexBUnaSolaExcepcionEnElCorte (Cubierto)
open CodexBTodoViajeroTocaLaUltimaTerceraParte (cabecera punto frente pertenece en_frente extremo contiene crece sube cubre)
open CodexBElFrenteConservaCadaClase (representa cubierto)
open CodexBElDestinoAltoRecuerdaAlBajo (nivel escala bajo escribe limite nivel_punto base pareja comprime)
open CodexBLosPisosDelFrenteTernario (celda piso tabla posiciones ubica forma altura pertenece_tabla tamano)
open CodexBElFrenteAgotaLosPisos (sitio ubica_punto piso_de hasta aparece agota)
open CodexBDosMandosParaElFrente (boton gira sube_piso botones creacion ambas)
open CodexBReglasDeLaVueltaYElAscenso (formulas mismo arriba divide unico)
open CodexBVentanaTernaria (largo periodo recorta)
open CodexBUnaSolaVueltaPorPiso (en_piso vueltas recorre cierra)
open CodexBEncuentroDieciseis (viajero)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas)
open CodexBTodasLasPrimerasUvesDeUnaSubfamilia (Uve)
open CodexBElPrecioDeUnCicloDesconocido (Periodico)
open CodexBCadaAscensoEsCandidatoAUve (resto candidata mod_nueve siguiente)
open CodexBCadaCandidataTieneOrigenUnico (centro normal pertenece_centro mismo_centro destino entrada)
open CodexBDosOCuatroPosicionesPorEntrada (ancho hijo desfase posicion arranca sigue nueve lee candidato)
open CodexBElOrigenDeCadaPosicion (ancla origen entra recupera unico_origen biyeccion)
open CodexBElPrecioDeLaDireccionEnElFrente (precio fecha cotas completa)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def tipo (n : ℕ) := if n%3=0 then 0 else 1
def salto (n : ℕ) := if n%3=2 then 2 else 0

def posicionT : ℕ → ℕ → ℕ → ℕ
  | 0,_,b => hijo 2 b
  | k+1,n,b => hijo (posicionT k (n/3) (tipo n)) (salto n+b)

theorem tipo_bit (n : ℕ) : tipo n<2 := by unfold tipo;split <;> omega

theorem unidad_bit (p : x∈piso w) (h : i<ancho x) :
    hijo x i%3=2-i%2 := by
  cases w with
  | zero =>
    simp only [piso,mem_singleton] at p
    subst x
    have v : i<2 := by simpa [ancho] using h
    interval_cases i <;> decide +kernel
  | succ k =>
    have v := nueve p
    unfold ancho at h
    have l : i<4 := by split at h <;> omega
    interval_cases i <;> split at h <;> omega

theorem legal (h : x%3=2-tipo n) (v : b<2) : salto n+b<ancho x := by
  unfold tipo at h
  unfold ancho salto
  split_ifs at * <;> omega

theorem paridad (n b : ℕ) (v : b<2) : (salto n+b)%2=b := by
  unfold salto
  split <;> omega

theorem forma (k n : ℕ) (h : b<2) :
    posicionT k n b∈piso (k+1) ∧ posicionT k n b%3=2-b := by
  induction k generalizing n b with
  | zero =>
    have v : 2∈piso 0 := by simp [piso]
    have g : b<ancho 2 := h
    rw [posicionT]
    exact ⟨posicion v _,by rw [unidad_bit v g,Nat.mod_eq_of_lt h]⟩
  | succ k ih =>
    obtain ⟨p,t⟩ := ih (n/3) (tipo_bit n)
    rw [posicionT]
    exact ⟨posicion p _,by rw [unidad_bit p (legal t h),paridad n b h]⟩

theorem hijos (k n : ℕ) (h : b<2) :
    salto n+b<ancho (posicionT k (n/3) (tipo n)) := legal (forma k (n/3) (tipo_bit n)).2 h

end CodexBUnTritoPorPisoYUnBitFinal
#print axioms CodexBUnTritoPorPisoYUnBitFinal.tipo_bit
#print axioms CodexBUnTritoPorPisoYUnBitFinal.unidad_bit
#print axioms CodexBUnTritoPorPisoYUnBitFinal.legal
#print axioms CodexBUnTritoPorPisoYUnBitFinal.paridad
#print axioms CodexBUnTritoPorPisoYUnBitFinal.forma
#print axioms CodexBUnTritoPorPisoYUnBitFinal.hijos
