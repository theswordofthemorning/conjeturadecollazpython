import CodexBAvocetasLaSeparacionDeLosDosFactores

/- Codex B · R1135 · Avocetas. Se extraen dos potencias de dos y tres con exponentes acotados por el plazo más dos. El factor común del tramo se cancela. -/
namespace CodexBAvocetasLosExponentesDeUnaCita
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasReflejo (retro simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLasDosEscalasDelReflejo (escala cae pos suelo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (extra adicion)
open CodexBAvocetasUnSextoDelFactor (seis)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u v w x y z A B C D E F G H L M N P Q R U V X : ℕ}
open CodexBAvocetasUnaColumnaJuntoAUnaFraccion (indice rama coef mas cabe delante prefijo llega)
open CodexBAvocetasMedirCualquierReloj (Cerca Vista antes luego)
open CodexBAvocetasLaSeparacionDeLosDosFactores (todas escala_mas Razones separa)

def Casi (B D : ℕ) :=
  ∃ a b i j, i≤D ∧ j≤D ∧ Razones B (2^j*3^a) (2^i*3^b)

theorem cancela (h : 0<c) (r : Razones B (c*L) (c*R)) : Razones B L R := by
  obtain ⟨l,f,g⟩ := r
  rw [←Nat.mul_sub,mul_left_comm] at f
  rw [←Nat.mul_sub,mul_left_comm B,mul_left_comm 2] at g
  exact ⟨Nat.lt_of_mul_lt_mul_left l,Nat.le_of_mul_le_mul_left f h,
    Nat.le_of_mul_le_mul_left g h⟩

theorem indices (l : 0<q) (h : q≤3) : ∃ u v, u≤2 ∧ q+1=2^u*3^v := by
  interval_cases q
  · exact ⟨1,0,by decide,rfl⟩
  · exact ⟨0,1,by decide,rfl⟩
  exact ⟨2,0,by decide,rfl⟩

theorem cita (h : 16*e≤2^b) (l : 1≤s) (r : 4≤2^s) (g : 16*2^(s+t)≤escala b e)
    (u : 0<q) (v : q≤3) (c : Cita (b+s+t) (rama b s e 0) (rama b s e q)) :
    Casi (2^s) (b+s+t+2) := by
  obtain ⟨i,f,j,p,x⟩ := c
  obtain ⟨a,_,A⟩ := todas h l g f 0
  obtain ⟨m,_,M⟩ := todas h l g p q
  have d := escala_mas A (2^j)
  have n := escala_mas M (2^i)
  rw [x,mul_left_comm (2^j) (2^i),coef,zero_add,mul_one] at d
  unfold coef at n
  have z := separa r (by positivity) (by omega : 2≤q+1) d n
  obtain ⟨w,y,L,o⟩ := indices u v
  refine ⟨a,m+y,i+w,j,by omega,by omega,?_⟩
  apply cancela (by positivity : 0<2^b)
  rw [show 2^b*(2^j*3^a)=2^j*(2^b*3^a) by ring,
    show 2^b*(2^(i+w)*3^(m+y))=(q+1)*(2^i*(2^b*3^m)) by rw [pow_add,pow_add,o];ring]
  exact z

end CodexBAvocetasLosExponentesDeUnaCita
#print axioms CodexBAvocetasLosExponentesDeUnaCita.cancela
#print axioms CodexBAvocetasLosExponentesDeUnaCita.indices
#print axioms CodexBAvocetasLosExponentesDeUnaCita.cita
