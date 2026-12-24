import CodexBCadaAscensoEsCandidatoAUve

/- Codex B · R546. La entrada impar caracteriza exactamente los puntos con dos predecesores admisibles. El origen en el piso anterior se recupera con la inversa impar y una reducción modular. -/
namespace CodexBCadaCandidataTieneOrigenUnico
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def centro (w n : ℕ) := 2*3^w+n%3^w

theorem normal (w n : ℕ) : centro w n≡n [MOD 3^w] := by
  unfold centro
  rw [add_comm]
  exact (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_mod _ _)

theorem pertenece_centro (u : n%3≠0) (w : ℕ) : centro w n∈piso w := by
  cases w with
  | zero => simp [centro,piso,Nat.mod_one]
  | succ w =>
    have v : 3∣3^(w+1) := by rw [pow_succ];exact Nat.dvd_mul_left _ _
    have e := Nat.ModEq.of_dvd v (normal (w+1) n)
    have h : centro (w+1) n%3≠0 := fun t=>u (Eq.trans e.symm t)
    have l : n%3^(w+1)<3^(w+1) := Nat.mod_lt _ (by positivity)
    rw [sitio]
    exact ⟨by unfold centro;omega,by unfold centro;omega,h⟩

theorem mismo_centro (p : x∈piso w) : centro w x=x :=
  unico (pertenece_centro (forma p).2.2 w) p (normal _ _)

theorem destino (p : x∈piso w) (q : y∈piso (w+1)) :
    sube_piso x=y ↔ 3*x+1≡2*y [MOD 3^(w+1)] := by
  constructor
  · rintro rfl
    exact (CodexBReglasDeLaVueltaYElAscenso.impar p).symm
  intro e
  have t := (CodexBReglasDeLaVueltaYElAscenso.impar p).trans e
  have g : Nat.Coprime (3^(w+1)) 2 := (show Nat.Coprime 3 2 by decide).pow_left _
  exact unico (arriba p) q (Nat.ModEq.cancel_left_of_coprime g.gcd_eq_one t)

theorem entrada (q : y∈piso (w+1)) (h : DosRamas y) :
    centro w (2*y/3)∈piso w ∧ sube_piso (centro w (2*y/3))=y := by
  unfold DosRamas at h
  have g := pertenece_centro (by omega : (2*y/3)%3≠0) w
  have f : 3*(2*y/3)+1=2*y := by omega
  refine ⟨g,(destino g q).mpr ?_⟩
  have v := (Nat.ModEq.mul_left' 3 (normal w (2*y/3))).add_right 1
  rw [f] at v
  rwa [pow_succ']

theorem exacto (q : y∈piso (w+1)) :
    (∃ x∈piso w, sube_piso x=y) ↔ DosRamas y := by
  constructor
  · rintro ⟨x,p,rfl⟩
    exact candidata p
  intro h
  exact ⟨_,entrada q h⟩

end CodexBCadaCandidataTieneOrigenUnico
#print axioms CodexBCadaCandidataTieneOrigenUnico.normal
#print axioms CodexBCadaCandidataTieneOrigenUnico.pertenece_centro
#print axioms CodexBCadaCandidataTieneOrigenUnico.mismo_centro
#print axioms CodexBCadaCandidataTieneOrigenUnico.destino
#print axioms CodexBCadaCandidataTieneOrigenUnico.entrada
#print axioms CodexBCadaCandidataTieneOrigenUnico.exacto
