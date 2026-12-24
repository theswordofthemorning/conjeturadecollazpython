import CodexBAvocetasSiNingunSufijoPesaMasGanaElRelojCompleto

/- Codex B · R1918 · Avocetas. Sin cota sobre los relojes ni el origen, con plazo rival a lo sumo el propio, una reunión desde un menor fuerza una llegada de pendiente mayor si los prefijos propios no llegan a triplicar. -/
namespace CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura Atajo)
open CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa (Record)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (SinAtajo ConAtajo alternativas)
open CodexBAvocetasTodaLaGuiaOUnSoloAtajo (libre toda_copia)
open CodexBAvocetasUnSoloCertificadoImpideTodosLosAdelantosHastaUnRecord (congela)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (dobla paridad avance ultimo tramo valor cero uno siguiente orden)
open CodexBAvocetasSiNingunSufijoPesaMasGanaElRelojCompleto (Supera separar obliga a_tiempo)

def BajoTres (d n : ℕ) := ∀i≤d,3^peso i n<3*2^i

theorem otra (a : BajoTres d n) (t : i≤d) (b : tramo d i n<tramo k i x) :
    Supera n d i (ultimo k i x) := by
  have p := a (d-i) (Nat.sub_le ..)
  have z := Nat.pow_le_pow_right (by decide : 0<3) b
  rw [pow_succ] at z
  unfold Supera
  rw [separar t,pow_add]
  calc
    _ < 2^i*(3*2^(d-i)*3^tramo d i n) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right p (by positivity)) (by positivity)
    _ = 2^(i+(d-i))*(3^tramo d i n*3) := by rw [pow_add];ring
    _ ≤ _ := by rw [Nat.add_sub_of_le t];exact Nat.mul_le_mul_left _ z

theorem gana (a : BajoTres d n) (l : k≤d) (e : iterar k x=iterar d n) (p : x<n) :
    ∃i≤k,iterar i (ultimo k i x)=iterar d n ∧ Supera n d i (ultimo k i x) := by
  by_cases h : ∀i<k,tramo k i x≤tramo d i n
  · exact ⟨k,le_rfl,by rw [ultimo,Nat.sub_self,iterar,e],
      by rw [ultimo,Nat.sub_self,iterar];exact a_tiempo l e p h⟩
  push Not at h
  obtain ⟨i,t,b⟩ := h
  exact ⟨i,t.le,by rw [ultimo,←sumar,Nat.sub_add_cancel t.le,e],otra a (by omega) b⟩

theorem recorta (a : BajoTres d n) (l : K≤d) (t : Realiza n d K) : Busca n d K := by
  obtain ⟨k,u,x,p,e⟩ := t
  obtain ⟨i,v,g,b⟩ := gana a (u.trans l) e p
  exact ⟨i,v.trans u,_,g,Or.inl b⟩

theorem esencial (h : Ras d n) : BajoTres d n := by
  intro i t
  rw [h i t]
  exact estricto _

end CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor
#print axioms CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor.otra
#print axioms CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor.gana
#print axioms CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor.recorta
#print axioms CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor.esencial
