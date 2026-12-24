import CodexBAvocetasNingunRelojAntesDelCorte

/- Codex B · R1109 · Avocetas. En las alturas de crecimiento suficiente basta mirar los encuentros de las cuatro llegadas. La escala deja espacio para comparar enteros y residuos por separado. -/
namespace CodexBAvocetasTodoElRelojEnLaLlegada
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasReflejo (menos retro vivo simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLevantarElReflejo (partir)
open CodexBAvocetasDosRazones (pocos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
attribute [local irreducible] CodexBAvocetasReflejo.retro CodexBAvocetasPesoReflejado.cuenta
variable {a b c d e h i j k l m n p q r s t u v w x y z H W L M N P : ℕ}
open CodexBAvocetasLasDosEscalasDelReflejo (escala pos tope sube techo cae suelo mitad)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas Cuatro izq der)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (ramas lista prefijo corte valor extra adicion)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
variable {A B D E F G J K Q R U V X : ℕ}
open CodexBAvocetasElPrecioDeUnRelojAnterior (separa grande gasto)
open CodexBAvocetasElPocoCrecimientoDeUnaVisita (coste umbral tiempo lento grande_umbral)
open CodexBAvocetasNingunRelojAntesDelCorte (Alta alta espacio previo)
open CodexBAvocetasTrasladarLasDosReuniones (cambia lee)

def tableroK (d k t : ℕ) := acierta (d+t) (ramas d k)

theorem cita (g : Alta d k t) (h : 0<k) (z : 3≤t) (P : p≤3) (Q : q≤3) :
    Cita (d+t) (ramas d k p) (ramas d k q) ↔
    Cita t (lista (escala d k) (retro d k) p) (lista (escala d k) (retro d k) q) := by
  have b := espacio g
  have l : k≤2^d := by omega
  constructor
  · rw [puntas]
    rintro (⟨a,s,e⟩|⟨a,s,e⟩)
    · have u : d≤a := le_of_not_ge fun c=>previo g h z c Q P e
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le u
      rw [sumar,valor l,sumar,valor l] at e
      exact ⟨i,by omega,t,le_rfl,e⟩
    have u : d≤a := le_of_not_ge fun c=>previo g h z c P Q e
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
    rw [sumar,valor l,sumar,valor l] at e
    exact ⟨t,le_rfl,j,by omega,e.symm⟩
  rintro ⟨i,u,j,r,e⟩
  exact ⟨d+i,by omega,d+j,by omega,by rw [sumar,valor l,sumar,valor l,e]⟩

theorem acierto (g : Alta d k t) (h : 0<k) (z : 3≤t) :
    tableroK d k t=true ↔ acierta t (lista (escala d k) (retro d k))=true :=
  lee fun _ p _ q=>cita g h z p q

theorem margen (g : Alta d k t) (h : 0<k) : 3^t*(retro d k+1)≤escala d k := by
  have e := lt_of_le_of_lt (grande_umbral t k) (alta g)
  have f := vivo h d
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^d by positivity)
  calc
    _ ≤ 2^d*(3^t*(2*retro d k)) := by gcongr;omega
    _ = 2*3^t*(2^d*retro d k) := by ring
    _ ≤ 2*3^t*(escala d k*k) := Nat.mul_le_mul_left _ (cae ..)
    _ = 2*3^t*k*escala d k := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ e.le

end CodexBAvocetasTodoElRelojEnLaLlegada
#print axioms CodexBAvocetasTodoElRelojEnLaLlegada.cita
#print axioms CodexBAvocetasTodoElRelojEnLaLlegada.acierto
#print axioms CodexBAvocetasTodoElRelojEnLaLlegada.margen
