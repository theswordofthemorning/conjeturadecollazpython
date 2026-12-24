import CodexBDosOCuatroPosicionesPorEntrada

/- Codex B · R548. La dirección vertical y la distancia horizontal se recuperan de cada posición. Los bloques de dos o cuatro lugares cubren el nivel siguiente sin solapamiento. -/
namespace CodexBElOrigenDeCadaPosicion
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 5400000


def ancla (w y : ℕ) := centro (w+1) (2^desfase y*y)
def origen (w y : ℕ) := centro w (2*ancla w y/3)

theorem calculo (p : y∈piso (k+2)) :
    ((2^desfase y*y)%9=2 ∧ desfase y<4) ∨ ((2^desfase y*y)%9=8 ∧ desfase y<2) := by
  obtain ⟨a,_,b⟩ := forma p
  have t : 9≤3^(k+2) := Nat.pow_le_pow_right (by decide : 0<3) (show 2≤k+2 by omega)
  have g : y≠7 := by omega
  have f : y%9=1 ∨ y%9=2 ∨ y%9=4 ∨ y%9=5 ∨ y%9=7 ∨ y%9=8 := by omega
  rw [Nat.mul_mod (2^desfase y)]
  unfold desfase
  rw [ite_eq_right g]
  rcases f with r|r|r|r|r|r <;> rw [r] <;> decide

theorem entra (p : y∈piso (w+1)) :
    ancla w y∈piso (w+1) ∧ gira^[desfase y] (ancla w y)=y := by
  have g := pertenece_centro (CodexBPasoTernario.unidad y (forma p).2.2 (desfase y)) (w+1)
  exact ⟨g,(CodexBUnaSolaVueltaPorPiso.punto g p _).mpr (normal ..).symm⟩

theorem recupera (p : y∈piso (w+1)) :
    origen w y∈piso w ∧ desfase y<ancho (origen w y) ∧ hijo (origen w y) (desfase y)=y := by
  cases w with
  | zero =>
    obtain ⟨a,b,c⟩ := forma p
    have v : y=7 ∨ y=8 := by norm_num at a b;omega
    rcases v with rfl|rfl <;> decide +kernel
  | succ k =>
    obtain ⟨v,u⟩ := entra p
    have h : ancla (k+1) y%9=(2^desfase y*y)%9 := by
      exact Nat.ModEq.of_dvd (show 9∣3^(k+2) by rw [pow_add];exact Nat.dvd_mul_left _ _)
        (normal _ _)
    have f : ((2^desfase y*y)%9=2 ∧ desfase y<4) ∨
        ((2^desfase y*y)%9=8 ∧ desfase y<2) := calculo p
    have e : DosRamas (ancla (k+1) y) := by unfold DosRamas;omega
    obtain ⟨l,t⟩ := entrada v e
    unfold origen
    refine ⟨l,?_,?_⟩
    · have q := resto l
      rw [t] at q
      unfold ancho
      split_ifs <;> omega
    unfold hijo
    rwa [t]

theorem unico_origen (p : x∈piso w) (h : i<ancho x) :
    origen w (hijo x i)=x := by
  obtain ⟨l,_,t⟩ := recupera (posicion p i)
  rw [lee p h] at t
  have f := vueltas (arriba l) i
  have g := vueltas (arriba p) i
  rw [←hijo, t] at f
  exact CodexBCadaAscensoEsCandidatoAUve.inyectiva l p (unico (arriba l) (arriba p) (f.symm.trans g))

theorem biyeccion (p : x∈piso w) (v : i<ancho x) (q : y∈piso w) (t : j<ancho y)
    (e : hijo x i=hijo y j) : x=y ∧ i=j := by
  have s := congrArg (origen w) e
  have h := congrArg desfase e
  rw [unico_origen p v,unico_origen q t] at s
  rw [lee p v,lee q t] at h
  exact ⟨s,h⟩

end CodexBElOrigenDeCadaPosicion
#print axioms CodexBElOrigenDeCadaPosicion.calculo
#print axioms CodexBElOrigenDeCadaPosicion.entra
#print axioms CodexBElOrigenDeCadaPosicion.recupera
#print axioms CodexBElOrigenDeCadaPosicion.unico_origen
#print axioms CodexBElOrigenDeCadaPosicion.biyeccion
