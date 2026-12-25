import CodexBAvocetasNuevePasosPorTritoBastanParaSerMenor

/- Codex B · R2109 · Avocetas. Cada progresión de impares fijada
en ambas bases contiene otra con socio menor en el primer paso.
No hace falta fijar un solo bit adicional. -/
namespace CodexBAvocetasCadaProgresionImparContieneUnaReglaAlPrimerPaso
open Salidas (iterar T sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo)
open CodexBAvocetasUnaEntradaImparPorCadaTritoImpuesto (inversa)
open CodexBAvocetasUnaContinuacionTernariaDaLaRachaElegida (racha)
open CodexBAvocetasNuevePasosPorTritoBastanParaSerMenor (orden)

def largo (U : ℕ) := 5*(U+1)

def Regla (x U : ℕ) :=
  x%2=1 ∧ ∃k≤9*(U+1),∃y, 0<y ∧ y<x ∧ iterar k y=T x ∧
    peso k y=6*(U+1) ∧ 2^k*3≤2*3^(6*(U+1))

variable {x D U : ℕ}

theorem impar (l : 1≤D) (h : x%2=1) (U t : ℕ) :
    (x+modulo D U*t)%2=1 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [modulo,pow_add,pow_one,mul_assoc,mul_assoc (2:ℕ),Nat.add_mul_mod_self_left,h]

theorem fase (l : 1≤D) (h : x%2=1) (p : 1≤U) :
    ∃q<3^largo U, Regla (x+modulo D U*q) U := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  have t : (T x)%3≠0 := by unfold T;split <;> omega
  obtain ⟨k,b,c,_,_,e,w⟩ := inversa t (U+1)
  obtain ⟨q,r,y,j,f,u⟩ := racha c (k+d) (5*(U+1)) (by omega)
  have z := impar (D:=1+d) (by omega) h U q
  have g : iterar (5*(U+1)+k) y=T (x+modulo (1+d) U*q) := by
    rw [sumar,f,pow_add,mul_assoc,(alzar ..).1,e,w]
    have a : T (x+modulo (1+d) U*q)=T x+3^(U+1)*(2^d*q) := by
      have a : peso 1 x=1 := by simp [peso,h]
      rw [modulo,pow_add,mul_assoc,mul_assoc]
      change iterar 1 (x+2^1*(2^d*(3^U*q)))=iterar 1 x+_
      rw [(alzar ..).1,a,pow_succ]
      ring
    exact a.symm
  have v : peso (5*(U+1)+k) y=6*(U+1) := by
    rw [Cota.sumaPeso,f,pow_add,mul_assoc,(alzar ..).2,u,w]
    omega
  obtain ⟨a,s⟩ := orden (by omega : 2≤U+1) (by omega : 5*(U+1)+k≤9*(U+1))
    (by omega) g v
  exact ⟨q,r,z,_,by omega,y,j,a,g,v,s⟩

end CodexBAvocetasCadaProgresionImparContieneUnaReglaAlPrimerPaso
#print axioms CodexBAvocetasCadaProgresionImparContieneUnaReglaAlPrimerPaso.impar
#print axioms CodexBAvocetasCadaProgresionImparContieneUnaReglaAlPrimerPaso.fase
