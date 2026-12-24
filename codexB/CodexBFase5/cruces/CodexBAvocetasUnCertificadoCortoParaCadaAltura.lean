import CodexBAvocetasLosDosBordesEnUnaSolaLectura

/- Codex B · R1415 · Avocetas. Cada altura positiva tiene un certificado por cuatro enteros que da los dos factores simultáneamente. -/
namespace CodexBAvocetasUnCertificadoCortoParaCadaAltura
open CodexBAvocetasElCocienteDeUnaDiferencia (Razon)
open CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos (Superior)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope valida crece)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo valida_sup crece_sup)
open CodexBAvocetasUnMaximoSinEmpates (unidad)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasDosFraccionesConsecutivas (Par inicio paso)
open CodexBAvocetasElIntervaloAntesDeLaMediante (lado_menor lado_mayor entre)
open CodexBAvocetasRestarLosDosExtremos (resta_izq resta_der)
open CodexBAvocetasLaSeparacionSeHeredaPorResta (menor mayor)
open CodexBAvocetasLosDosBordesEnUnaSolaLectura (cociente division exacto exacto_sup)

def Cubre (d a r b s : ℕ) := Par a r b s ∧ a≤d ∧ b≤d ∧ d<a+b

theorem sigue (h : Cubre d a r b s) : ∃u v j k, Cubre (d+1) u v j k := by
  obtain ⟨t,p,q,l⟩ := h
  by_cases g : d+1<a+b
  · exact ⟨a,r,b,s,t,by omega,by omega,g⟩
  have i := t.izquierda
  have e := t.derecha
  rcases paso t with u|u
  · exact ⟨_,_,_,_,u,by omega,by omega,by omega⟩
  exact ⟨_,_,_,_,u,by omega,by omega,by omega⟩

theorem existe (p : 0<d) : ∃a r b s, Cubre d a r b s := by
  induction d, p using Nat.le_induction with
  | base => exact ⟨_,_,_,_,inicio,le_rfl,le_rfl,by decide⟩
  | succ _ _ ih =>
    obtain ⟨_,_,_,_,h⟩ := ih
    exact sigue h

theorem certificado (h : Cubre d a r b s) :
    tope d=cociente (2^a) (3^r) ∧ techo d=cociente (3^s) (2^b) :=
  ⟨exacto h.1 h.2.1 h.2.2.2,exacto_sup h.1 h.2.2.1 h.2.2.2⟩

end CodexBAvocetasUnCertificadoCortoParaCadaAltura
#print axioms CodexBAvocetasUnCertificadoCortoParaCadaAltura.sigue
#print axioms CodexBAvocetasUnCertificadoCortoParaCadaAltura.existe
#print axioms CodexBAvocetasUnCertificadoCortoParaCadaAltura.certificado
