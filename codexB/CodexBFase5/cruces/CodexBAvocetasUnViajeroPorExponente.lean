import CodexBAvocetasDosPosibilidadesLocales

/- Codex B · R825 · Avocetas. Cada coincidencia de pendientes procede de una de dos fórmulas. Se pide a un solo viajero alcanzar 1 o 2 con presupuesto de impares fijado por el exponente. -/
namespace CodexBAvocetasUnViajeroPorExponente
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBAvocetasElPesoDeLasDosParejas (ancho)
open CodexBAvocetasLosTresOrigenes (Origen temprana)
open CodexBAvocetasLosTresPesosDelFiltro (tramo mismo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasContraccion (positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

open CodexBAvocetasLosDosRelojesFinales
open CodexBAvocetasCuatroEnProgresion (Cuatro)
variable {K w x p q r s t : ℕ}

open CodexBAvocetasCuandoCoincidenLasPendientes (Igual Local datos limites desfase reduce)
variable {y v m : ℕ}

open CodexBAvocetasDosPosibilidadesLocales (Opciones clasifica segunda)
variable {e : ℕ}

def objetivo (e : ℕ) := if e%2=0 then 1 else 2
def prefijo (e : ℕ) := if e%2=0 then 1 else 3
def viajero (e : ℕ) := iterar 4 (objetivo e+3^e*prefijo e)
def Llega (e K : ℕ) :=
  iterar K (viajero e)=objetivo e ∧ peso K (viajero e)+2≤e

theorem parte (h : Caso K w x p q r s t) (g : Igual K w x r s t) :
    q=0 ∧ p=prefijo (w+peso K x+2) ∧ iterar K x=objetivo (w+peso K x+2) := by
  obtain ⟨_,a,b,c,d,i,j,k,u,v,z⟩ := datos h.orden
  obtain ⟨_,f,o⟩ := segunda h g
  have f₀ : p≠0 := by
    rintro rfl
    have m := primera_corta h
    rw [mul_zero,add_zero] at m
    have n : iterar 4 (iterar K x)≤2 := by
      rcases o with ⟨_,l,_⟩|⟨_,l,_⟩ <;> rw [l] <;> decide +kernel
    have A : 9≤ancho K w := by
      unfold ancho
      have g₀ : 0<2^K := by positivity
      have g₁ : 0<3^w := by positivity
      exact le_trans (by omega : 9≤2^K*9) (Nat.le_mul_of_pos_right _ g₁)
    have := Nat.le_mul_of_pos_right (ancho K w) (by omega : 0<q)
    omega
  unfold prefijo objetivo
  rcases o with ⟨l,m,n⟩|⟨l,m,n⟩
  · rw [ite_eq_left l,ite_eq_left l]
    omega
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  omega

theorem necesario (h : Caso K w x p q r s t) (g : Igual K w x r s t) :
    let e := w+peso K x+2
    x=viajero e ∧ Llega e K ∧ w+peso K (viajero e)+2=e := by
  dsimp only
  obtain ⟨rfl,b,c⟩ := parte h g
  have a := primera_corta h
  rw [mul_zero,add_zero,Q,b,c] at a
  have v : x=viajero (w+peso K x+2) := a.symm
  refine ⟨v,?_,?_⟩
  · unfold Llega
    rw [←v]
    exact ⟨c,by omega⟩
  rw [←v]

end CodexBAvocetasUnViajeroPorExponente
#print axioms CodexBAvocetasUnViajeroPorExponente.parte
#print axioms CodexBAvocetasUnViajeroPorExponente.necesario
