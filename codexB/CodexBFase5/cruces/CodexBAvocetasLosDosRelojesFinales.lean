import CodexBAvocetasCuartaDiferencia

/- Codex B · R815 · Avocetas. Se orientan las dos citas de cada origen. Al llegar a K, las entradas tienen paso Q y un valor común entre cero y Q. -/
namespace CodexBAvocetasLosDosRelojesFinales
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBAvocetasElPesoDeLasDosParejas (ancho)
open CodexBAvocetasLosTresOrigenes (Origen temprana)
open CodexBAvocetasLosTresPesosDelFiltro (tramo mismo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasContraccion (positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

open CodexBAvocetasCuatroEnProgresion (Cuatro)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasReflejo (interior)
open CodexBAvocetasUnSoloEmparejamientoLocal (fila)

def Orden (p q r s : ℕ) := Cuatro p q r s ∨ Cuatro p q s r
def Q (K w x : ℕ) := 3^(w+peso K x+2)
def rama (K w x p : ℕ) := x+ancho K w*p

structure Caso (K w x p q r s t : ℕ) : Prop where
  origen : Origen K w x
  orden : Orden p q r s
  tiempo : t≤K+4
  primera : iterar (K+4) (rama K w x p)=rama K w x q
  segunda : iterar (K+4) (rama K w x r)=iterar t (rama K w x s)

variable {K w x p q r s t : ℕ}

theorem orienta (l : 0<K) (e : Origen K w x) : ∃ p q r s t, Caso K w x p q r s t := by
  obtain ⟨K,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  obtain ⟨p,q,r,s,c,f,g⟩ := temprana e
  rcases (puntas ..).mp g with ⟨t,a,b⟩|⟨t,a,b⟩
  · exact ⟨p,q,s,r,t,e,Or.inr c,a,f,b.symm⟩
  exact ⟨p,q,r,s,t,e,Or.inl c,a,f,b.symm⟩

theorem cambio (K w x : ℕ) : Q K w x=3^peso K x*(9*3^w) := by
  unfold Q
  ring

theorem posicion (h : 0<x) (l : x<ancho K w) : 0 < iterar K x ∧ iterar K x<Q K w x := by
  rw [cambio]
  exact ⟨positivo h _,interior (y:=ancho K w-x) (by
    rw [Nat.add_sub_of_le l.le];unfold ancho;ring) (by omega)⟩

theorem traslada (K w x p : ℕ) :
    iterar K (rama K w x p)=iterar K x+Q K w x*p := by
  rw [rama,ancho,show 2^K*9*3^w*p=2^K*(9*3^w*p) by ring,(alzar ..).1,cambio]
  ring

theorem pesa (K w x p t : ℕ) :
    peso (K+t) (rama K w x p)=peso K x+peso t (iterar K x+Q K w x*p) := by
  rw [Cota.sumaPeso,traslada,rama,mismo le_rfl]

theorem extremos (K w x p : ℕ) :
    peso K x≤peso (K+4) (rama K w x p) ∧ peso (K+4) (rama K w x p)≤peso K x+4 := by
  rw [pesa]
  have := pocos 4 (iterar K x+Q K w x*p)
  omega

theorem primera_corta (h : Caso K w x p q r s t) :
    iterar 4 (iterar K x+Q K w x*p)=x+ancho K w*q := by
  rw [←traslada,←Salidas.sumar,h.primera,rama]

end CodexBAvocetasLosDosRelojesFinales
#print axioms CodexBAvocetasLosDosRelojesFinales.orienta
#print axioms CodexBAvocetasLosDosRelojesFinales.cambio
#print axioms CodexBAvocetasLosDosRelojesFinales.posicion
#print axioms CodexBAvocetasLosDosRelojesFinales.traslada
#print axioms CodexBAvocetasLosDosRelojesFinales.pesa
#print axioms CodexBAvocetasLosDosRelojesFinales.extremos
#print axioms CodexBAvocetasLosDosRelojesFinales.primera_corta
