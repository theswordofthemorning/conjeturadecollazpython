import CodexBAvocetasLosImparesDelBorde

/- Codex B · R1086 · Avocetas. Desde altura 3t+3 ningún extremo al plazo d+t puede encontrarse con la palabra inicial de d impares si t es al menos tres. -/
namespace CodexBAvocetasNoVolverAlTramoImpar
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas Cuatro izq der)
open CodexBAvocetasCopias (puntas Visita amplia)
open CodexBAvocetasDecision (acierta lectura tablero)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasUnSaltoQueVuelveAlIntervalo (impares)
open CodexBAvocetasUnaColumnaDePesoAlto (unos)
open CodexBAvocetasElRestoAlSumarUno (resto identidad limite nulo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}
open CodexBAvocetasLosImparesDelBorde (fila mas parte final positivo distancia)

theorem salto (A : 3≤t) (D : 3*t+3≤d) (P : p≤3) (Q : q≤3) (ha : a≤d) :
    iterar a (fila (2^d) q)≠iterar (d+t) (fila (2^d) p) := by
  intro f
  rw [sumar,final] at f
  have e := identidad t (fila (3^d) p)
  rw [←f,parte ha,mas (by positivity)] at e
  have g : 3^a∣resto t (fila (3^d) p) := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (pow_dvd_pow (3 : ℕ) ha) (p+1)) (3^peso t (fila (3^d) p)))).mp
    rw [←e]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have l := Nat.le_of_dvd (positivo A P d) g
  have u : a<t := lt_of_not_ge fun h =>
    (l.trans_lt (limite ..)).not_ge (Nat.pow_le_pow_right (by decide) h)
  have j : 3^a*3^(d-a)≤2^t*(3^a*(2^(d-a)*(q+1))) := by
    rw [←pow_add,Nat.add_sub_of_le ha,e]
    exact (Nat.le_mul_of_pos_right (3^d) (Nat.succ_pos p)).trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right ..))
  have c := Nat.le_of_mul_le_mul_left (show 3^a*3^(d-a)≤3^a*(2^(d-a)*2^t*4) from
    j.trans (calc
      _ ≤ 2^t*(3^a*(2^(d-a)*4)) := by gcongr;omega
      _ = _ := by ring)) (by positivity)
  exact (distancia (by omega : 2*(t+2)≤d-a)).not_ge c

theorem cita (A : 3≤t) (D : 3*t+3≤d) (P : p≤3) (Q : q≤3) :
    Cita (d+t) (fila (2^d) p) (fila (2^d) q) ↔
      Cita t (fila (3^d) p) (fila (3^d) q) := by
  constructor
  · rw [puntas]
    rintro (⟨a,h,e⟩|⟨b,h,e⟩)
    · have u : d≤a := le_of_not_ge fun c=>salto A D Q P c e
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le u
      rw [sumar,sumar,final,final] at e
      exact ⟨i,by omega,t,le_rfl,e⟩
    have u : d≤b := le_of_not_ge fun c=>salto A D P Q c e
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
    rw [sumar,sumar,final,final] at e
    exact ⟨t,le_rfl,j,by omega,e.symm⟩
  rintro ⟨i,u,j,v,e⟩
  exact ⟨d+i,by omega,d+j,by omega,by rw [sumar,sumar,final,final,e]⟩

end CodexBAvocetasNoVolverAlTramoImpar
#print axioms CodexBAvocetasNoVolverAlTramoImpar.salto
#print axioms CodexBAvocetasNoVolverAlTramoImpar.cita
