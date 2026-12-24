import CodexBUnaSolaVueltaPorPiso

/- Codex B · R545. El término impar de la regla de actualización nunca sale del núcleo de candidatas común a cualquier subfamilia. La subida es inyectiva en cada piso. -/
namespace CodexBCadaAscensoEsCandidatoAUve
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem resto (p : x∈piso (k+1)) :
    (x%3=1 ∧ sube_piso x%9=2) ∨ (x%3=2 ∧ sube_piso x%9=8) := by
  have a := (forma p).2.2
  have f := (formulas p).2
  rw [pow_succ,pow_succ] at f
  rcases f with t|t <;> omega

theorem inicial : sube_piso 2=8 := by decide +kernel

theorem candidata (p : x∈piso w) : DosRamas (sube_piso x) := by
  cases w with
  | zero =>
    simp only [piso,mem_singleton] at p
    rw [p,inicial]
    exact Or.inr (by decide)
  | succ k =>
    rcases resto p with a|a
    · exact Or.inl a.2
    exact Or.inr a.2

theorem uve (v : viajero a) (p : x∈piso w) (b h : ℕ) :
    Uve a b h (sube_piso x) ↔ ¬Periodico (sube_piso x) :=
  CodexBTodasLasPrimerasUvesDeUnaSubfamilia.dos v (candidata p)

theorem inyectiva (p : x∈piso w) (q : y∈piso w) (e : sube_piso x=sube_piso y) : x=y := by
  have t := CodexBReglasDeLaVueltaYElAscenso.impar p
  rw [e] at t
  have h := (CodexBReglasDeLaVueltaYElAscenso.impar q).symm.trans t
  rw [pow_succ'] at h
  exact unico p q (Nat.ModEq.mul_left_cancel' (by decide : 3≠0)
    (Nat.ModEq.add_right_cancel' 1 h.symm))

theorem mod_nueve (p : x∈piso (k+2)) : (2*gira x)%9=x%9 := by
  have t := divide p
  have v : 9 ∣ 3^(k+2) := by rw [pow_add];exact Nat.dvd_mul_left _ _
  exact Nat.ModEq.of_dvd v t

theorem siguiente (p : x∈piso (k+2)) : gira x%9=(5*(x%9))%9 := by
  have t := mod_nueve p
  omega

end CodexBCadaAscensoEsCandidatoAUve
#print axioms CodexBCadaAscensoEsCandidatoAUve.resto
#print axioms CodexBCadaAscensoEsCandidatoAUve.inicial
#print axioms CodexBCadaAscensoEsCandidatoAUve.candidata
#print axioms CodexBCadaAscensoEsCandidatoAUve.uve
#print axioms CodexBCadaAscensoEsCandidatoAUve.inyectiva
#print axioms CodexBCadaAscensoEsCandidatoAUve.mod_nueve
#print axioms CodexBCadaAscensoEsCandidatoAUve.siguiente
