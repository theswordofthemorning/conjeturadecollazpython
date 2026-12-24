import CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible

/- Codex B · R1862 · Avocetas. Para llegar a la fecha cero se compara con uno. Un origen mayor que K por dos elevado a K permite decidir por pendientes todos sus plazos hasta K. -/
namespace CodexBAvocetasElPrimerRivalDelPropioDestino
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Gana Mejor)
open CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno (Primero)
open CodexBAvocetasUnSoloPesoParaElRivalMasRapido (cotas)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasSoloCuentanLosTritosDelRetraso (tritos mon)
open CodexBAvocetasElPeriodoReducidoDeLosDosRelojes (paso fecha)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza)
open CodexBAvocetasUnPeriodoEntreLaMitadYLosTresMedios (cabe)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa iguala)
open CodexBAvocetasSiElRivalLlegaDespuesLaDiferenciaEstaActiva (tarde)
open CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos (cupo ultima le_ultima activa_ultima exacta)
open CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible (vuelta misma_fecha)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}

theorem positiva (t : Opcion n 0 k x) : 0<k := by
  by_contra! h
  obtain ⟨e,u⟩ := t
  simp only [Nat.eq_zero_of_le_zero h,iterar,peso] at e u
  omega

theorem estricta (t : Opcion n 0 k x) : 2^k<3^peso k x := by
  have a := t.2
  simp only [peso,pow_zero,mul_one,one_mul] at a
  rcases a with l|⟨l,_⟩
  · exact l
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (positiva t).ne'
  exact (distinta j _ l).elim

theorem menor (t : Opcion n 0 k x) : x<n := by
  have e := t.1
  rw [iterar] at e
  have h := identidad k x
  rw [e] at h
  by_contra! l
  have p : 0<x := by
    by_contra! q
    have z : peso k 0=0 := by
      clear h e l t
      induction k with
      | zero => simp [peso]
      | succ i ih => simp [peso,T,ih]
    have a := estricta t
    rw [show x=0 by omega,z,pow_zero] at a
    have : 0<2^k := by positivity
    omega
  exact (Nat.mul_lt_mul_of_pos_right (estricta t) p).not_ge
    ((Nat.le_add_right ..).trans (h.ge.trans (Nat.mul_le_mul_left _ l)))

theorem relacion (t : Busca n 0 K) : Realiza n 0 K := by
  obtain ⟨k,l,x,u⟩ := t
  exact ⟨k,l,x,menor u,u.1⟩

theorem real_cero (a : K*2^K<n) : Realiza n 0 K ↔ Busca n 0 K := by
  refine ⟨fun t=>?_,relacion⟩
  obtain ⟨k,l,x,m⟩ := CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno.minimo (n:=n)
    (K:=K) (y:=iterar 0 n) t
  have p : 0<k := by
    by_contra! z
    have v := m.1
    have e := m.2.1
    simp only [Nat.eq_zero_of_le_zero z,iterar] at e
    omega
  refine ⟨k,l,x,m.2.1,Or.inl ?_⟩
  simp only [peso,pow_zero,one_mul,mul_one]
  by_contra! h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have v := lt_of_le_of_ne h (distinta j _).symm
  have s := (cotas m p).2
  rw [iterar] at s
  have r := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) l) ((pocos (j+1) x).trans l)
  have u := Nat.mul_le_mul_left (3^peso (j+1) x) m.1.le
  have z := Nat.mul_le_mul_right (3*n) (Nat.succ_le_of_lt v)
  have f := Nat.mul_le_mul_right (peso (j+1) x) v.le
  nlinarith only [s,r,u,z,f,a]

end CodexBAvocetasElPrimerRivalDelPropioDestino
#print axioms CodexBAvocetasElPrimerRivalDelPropioDestino.positiva
#print axioms CodexBAvocetasElPrimerRivalDelPropioDestino.estricta
#print axioms CodexBAvocetasElPrimerRivalDelPropioDestino.menor
#print axioms CodexBAvocetasElPrimerRivalDelPropioDestino.relacion
#print axioms CodexBAvocetasElPrimerRivalDelPropioDestino.real_cero
