import CodexBAvocetasCadaProgresionImparContieneUnaReglaAlPrimerPaso

/- Codex B · R2110 · Avocetas. Se conservan el mismo reloj y el
mismo socio afín desde el primer miembro de la subprogresión.
El paso del socio es una potencia de dos. -/
namespace CodexBAvocetasUnSocioDePasoBinarioParaTodosLosIndices
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasLaCitaYLosPesosDanLaReglaEnLaEsquina (orden)
open CodexBAvocetasCadaProgresionImparContieneUnaReglaAlPrimerPaso (largo Regla fase)

def Identidad (x D U k y : ℕ) := ∀t : ℕ,
  let X := x+modulo D (U+largo U)*t
  let Y := y+2^(D-1+k)*t
  0<Y ∧ Y<X ∧ iterar k Y=T X

variable {x D U k y : ℕ}

theorem alzar_regla (l : 1≤D) (r : Regla x U) :
    ∃k≤9*(U+1),∃y,Identidad x D U k y := by
  obtain ⟨h,k,b,y,p,v,e,w,a⟩ := r
  have j : U+largo U+1=6*(U+1) := by unfold largo; omega
  have f : peso 1 x=1 := by simp [peso,h]
  have s : 2^(D-1+k)≤modulo D (U+largo U) := by
    have g := orden (k:=k) l j.ge (by simpa using a : 2^k*3^1≤2^1*3^(6*(U+1)))
    rwa [j,Nat.sub_self,pow_zero,mul_one] at g
  refine ⟨k,b,y,fun t=>⟨by omega,Nat.add_lt_add_of_lt_of_le v (Nat.mul_le_mul_right _ s),?_⟩⟩
  have u : modulo D (U+largo U) = 2^1*(2^(D-1)*3^(U+largo U)) := by
    rw [modulo,←mul_assoc,←pow_add,Nat.add_sub_of_le l]
  change iterar k (y+2^(D-1+k)*t) = iterar 1 (x+modulo D (U+largo U)*t)
  rw [u,Nat.add_comm (D-1) k,pow_add,mul_assoc (2^k),mul_assoc (2^1),
    (alzar ..).1,(alzar ..).1,w,←j,pow_add,e,f]
  change T x+_=T x+_
  ring

theorem unica (l : 1≤D) (s : Identidad x D U k y) : Unica x D (U+largo U) :=
  ⟨1,l,k,y,2^(D-1+k),s⟩

theorem subfamilia (l : 1≤D) (h : x%2=1) (p : 1≤U) :
    ∃q<3^largo U,∃k≤9*(U+1),∃y,Identidad (x+modulo D U*q) D U k y := by
  obtain ⟨q,r,f⟩ := fase l h p
  exact ⟨q,r,alzar_regla l f⟩

end CodexBAvocetasUnSocioDePasoBinarioParaTodosLosIndices
#print axioms CodexBAvocetasUnSocioDePasoBinarioParaTodosLosIndices.alzar_regla
#print axioms CodexBAvocetasUnSocioDePasoBinarioParaTodosLosIndices.unica
#print axioms CodexBAvocetasUnSocioDePasoBinarioParaTodosLosIndices.subfamilia
