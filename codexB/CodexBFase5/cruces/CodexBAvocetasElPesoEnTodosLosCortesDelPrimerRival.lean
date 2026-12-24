import CodexBAvocetasTodaLaGuiaOUnSoloAtajo

/- Codex B · R1897 · Avocetas. En una primera llegada por pendiente al propio origen, todo sufijo propio de largo positivo se mantiene estrictamente por debajo del peso mínimo. -/
namespace CodexBAvocetasElPesoEnTodosLosCortesDelPrimerRival
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente Ras limite)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno (Primero)
open CodexBAvocetasUnSoloPesoParaElRivalMasRapido (normal entero)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa)
open CodexBAvocetasSiElRivalLlegaDespuesLaDiferenciaEstaActiva (tarde)
open CodexBAvocetasElPrimerRivalDelPropioDestino (real_cero menor positiva)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (Extremo)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura Atajo misma_respuesta)
open CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj (firme)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}

theorem anterior (m : Inicial n 0 (i+j) x) (a : 0< i) (b : 0<j) :
    peso j (iterar i x)<minimo j := by
  by_contra! v
  have p := (piso j).trans (Nat.pow_le_pow_right (by decide : 0<3) v)
  have r : 2^j<3^peso j (iterar i x) := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
    exact p.lt_of_ne (distinta s _)
  apply m.2 j (by omega)
  exact ⟨_,by rw [←sumar,m.1.1],Or.inl (by simpa only [peso,pow_zero,one_mul,mul_one] using r)⟩

theorem presion (m : Inicial n 0 k x) (a : 0< i) (b : i<k) :
    peso k x<peso i x+minimo (k-i) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le b.le
  rw [Nat.add_sub_cancel_left,suma]
  exact Nat.add_lt_add_left (anterior m a (by omega)) _

theorem reloj (m : Inicial n 0 k x) : Activa k ∧ peso k x=minimo k := by
  have h := tarde (s:=k) (d:=0) (x:=x) (n:=n) (by simpa only [Nat.zero_add] using m)
  simpa only [Nat.zero_add,peso] using h

theorem filtra (m : Inicial n 0 k x) (b : i≤k) :
    minimo i≤peso i x ∧ peso i x≤minimo k ∧ minimo k+i≤peso i x+k := by
  have h := limite (firme m) (Nat.lt_succ_of_le b)
  have s := suma i (k-i) x
  rw [Nat.add_sub_of_le b,(reloj m).2] at s
  have p := pocos (k-i) (iterar i x)
  omega

end CodexBAvocetasElPesoEnTodosLosCortesDelPrimerRival
#print axioms CodexBAvocetasElPesoEnTodosLosCortesDelPrimerRival.anterior
#print axioms CodexBAvocetasElPesoEnTodosLosCortesDelPrimerRival.presion
#print axioms CodexBAvocetasElPesoEnTodosLosCortesDelPrimerRival.reloj
#print axioms CodexBAvocetasElPesoEnTodosLosCortesDelPrimerRival.filtra
