import CodexBCadaCandidataTieneOrigenUnico

/- Codex B · R547. A cada entrada se le asignan las posiciones que siguen antes de la siguiente entrada. Si el origen vale uno módulo tres hay cuatro posiciones. Si vale dos hay dos. -/
namespace CodexBDosOCuatroPosicionesPorEntrada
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 4100000


def ancho (x : ℕ) := if x%3=1 then 4 else 2
def hijo (x i : ℕ) := gira^[i] (sube_piso x)
def desfase (y : ℕ) :=
  if y=7 then 1 else
  if y%9=2 ∨ y%9=8 then 0 else
  if y%9=1 ∨ y%9=4 then 1 else
  if y%9=5 then 2 else 3

theorem posicion (p : x∈piso w) (i : ℕ) : hijo x i∈piso (w+1) := en_piso (arriba p) i

theorem arranca (x : ℕ) : hijo x 0=sube_piso x := rfl
theorem sigue (x i : ℕ) : hijo x (i+1)=gira (hijo x i) := Function.iterate_succ_apply' _ _ _

theorem nueve (p : x∈piso (k+1)) :
    (x%3=1 ∧ hijo x 0%9=2 ∧ hijo x 1%9=1 ∧ hijo x 2%9=5 ∧ hijo x 3%9=7) ∨
    (x%3=2 ∧ hijo x 0%9=8 ∧ hijo x 1%9=4) := by
  have u (i : ℕ) : hijo x (i+1)%9=(5*(hijo x i%9))%9 := by
    rw [sigue];exact siguiente (posicion p i)
  have t := resto p
  rw [←arranca] at t
  rcases t with ⟨a,h⟩|⟨a,h⟩
  · refine Or.inl ⟨a,h,?_,?_,?_⟩
    · exact (u 0).trans (by rw [h])
    · have b : hijo x 1%9=1 := (u 0).trans (by rw [h])
      exact (u 1).trans (by rw [b])
    have b : hijo x 1%9=1 := (u 0).trans (by rw [h])
    have c : hijo x 2%9=5 := (u 1).trans (by rw [b])
    exact (u 2).trans (by rw [c])
  exact Or.inr ⟨a,h,(u 0).trans (by rw [h])⟩

theorem lee (p : x∈piso w) (v : i<ancho x) : desfase (hijo x i) = i := by
  cases w with
  | zero =>
    simp only [piso,mem_singleton] at p
    subst x
    have u : i<2 := by simpa [ancho] using v
    interval_cases i <;> decide +kernel
  | succ k =>
    have t := nueve p
    have q : 2*3^(k+2)≤hijo x i := (forma (posicion p i)).1
    have s : 3^(k+2)≥9 := Nat.pow_le_pow_right (by decide : 0<3) (show 2≤k+2 by omega)
    have b : hijo x i≠7 := by omega
    unfold ancho at v
    unfold desfase
    rw [ite_eq_right b]
    have l : i<4 := by split at v <;> omega
    interval_cases i <;> split_ifs at * <;> omega

theorem candidato (p : x∈piso w) (v : i<ancho x) :
    DosRamas (hijo x i) ↔ i=0 := by
  constructor
  · intro h
    have t := lee p v
    unfold DosRamas at h
    have e : hijo x i≠7 := by omega
    rwa [desfase,ite_eq_right e,ite_eq_left h,eq_comm] at t
  rintro rfl
  exact candidata p

theorem uves (p : x∈piso w) (b h : ℕ) (v : viajero a) :
    Uve a b h (hijo x 0) ↔ ¬Periodico (hijo x 0) :=
  CodexBCadaAscensoEsCandidatoAUve.uve v p b h

end CodexBDosOCuatroPosicionesPorEntrada
#print axioms CodexBDosOCuatroPosicionesPorEntrada.posicion
#print axioms CodexBDosOCuatroPosicionesPorEntrada.arranca
#print axioms CodexBDosOCuatroPosicionesPorEntrada.sigue
#print axioms CodexBDosOCuatroPosicionesPorEntrada.nueve
#print axioms CodexBDosOCuatroPosicionesPorEntrada.lee
#print axioms CodexBDosOCuatroPosicionesPorEntrada.candidato
#print axioms CodexBDosOCuatroPosicionesPorEntrada.uves
