import CodexBAvocetasElMismoTramoCadaVuelta

/- Codex B · R1051 · Avocetas. Si dos recorridos se encuentran con algún reloj anterior al corte, una de las dos llegadas visita a la otra. Si no hay esas visitas, todos los plazos se trasladan exactamente. -/
namespace CodexBAvocetasUnEncuentroAntesDeLaAltura
open Salidas (T iterar sumar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasLaFirmaDelSufijo (Firma)
open CodexBAvocetasElMismoTramoCadaVuelta (valor)
open CodexBAvocetasCertificado (Cuatro Juntas izq der)
open CodexBEncuentroDieciseis (continua)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y i j h d k p q r w : ℕ}

def Evita (x y : ℕ) := ∀ t, iterar t x≠y
def Separadas (x y : ℕ) := Evita x y ∧ Evita y x

theorem temprano (e : iterar i x=iterar j y) (a : i≤j) (b : i≤d) :
    iterar (j-i) (iterar d y)=iterar d x := by
  have t := continua e (d-i)
  rw [Nat.add_sub_of_le b,show j+(d-i)=d+(j-i) by omega,sumar] at t
  exact t.symm

theorem posterior (e : iterar i x=iterar j y) (g : Separadas (iterar d x) (iterar d y)) :
    d < i ∧ d<j := by
  rcases le_total i j with a|a
  · have t : d < i := lt_of_not_ge fun l=>g.2 _ (temprano e a l)
    exact ⟨t,by omega⟩
  have t : d<j := lt_of_not_ge fun l=>g.1 _ (temprano e.symm a l)
  exact ⟨by omega,t⟩

theorem exacto (g : Separadas (iterar d x) (iterar d y)) :
    Cita q x y ↔ d<q ∧ Cita (q-d) (iterar d x) (iterar d y) := by
  constructor
  · rintro ⟨i,a,j,b,e⟩
    obtain ⟨s,t⟩ := posterior e g
    refine ⟨by omega,i-d,by omega,j-d,by omega,?_⟩
    rw [←sumar,←sumar,Nat.add_sub_of_le s.le,Nat.add_sub_of_le t.le,e]
  rintro ⟨l,i,a,j,b,e⟩
  exact ⟨d+i,by omega,d+j,by omega,by rw [sumar,sumar,e]⟩

end CodexBAvocetasUnEncuentroAntesDeLaAltura
#print axioms CodexBAvocetasUnEncuentroAntesDeLaAltura.temprano
#print axioms CodexBAvocetasUnEncuentroAntesDeLaAltura.posterior
#print axioms CodexBAvocetasUnEncuentroAntesDeLaAltura.exacto
