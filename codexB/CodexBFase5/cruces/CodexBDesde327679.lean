import CodexBDetenidaPorCuatro

/- Codex B · Cada padre contiene el extremo de una pieza que
   procede del 327679 y termina allí. Comparar el mismo viajero
   después de cambiar el trito 23 permite destruir esa entrada. -/
namespace CodexBDesde327679
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBUltimoBrazo CodexBResiduoTrazo
open CodexBNudoDeV (En origen)
open CodexBNudoCorto CodexBAjusteEnlace CodexBDetenidaPorCuatro
open CodexBTextoDeUves CodexBDosExcepciones
variable {r s x y z b v : ℕ}

set_option maxRecDepth 60000 in
theorem padre : Padre 327679 := by rw [Padre];decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes
def salto := 2^99*3^22

theorem ajuste (p : Padre s) (l : v<3^b) :
    ∃ n, iterar 16 (P s (v+3^b*n))%4=0 := by
  have h : iterar 16 s<3^(2+peso 16 s) := by
    rw [add_comm,pow_add]
    exact tamano (b:=3^2) (CodexBTachaPadres.padres.2 s p).2
  have e : iterar 16 s+3^(2+peso 16 s)*v<3^(2+peso 16 s+b) := by
    rw [pow_add (3:ℕ) (2+peso 16 s) b]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ l)
    rw [Nat.mul_succ];omega
  obtain ⟨n,_,m,_,g⟩ := rectangulo (Nat.Coprime.pow (2+peso 16 s+b) 2
    (by decide : Nat.Coprime 3 2)) (by positivity) (by positivity) e (by decide : 0<2^2)
  have a : iterar 16 (P s (v+3^b*n))=iterar 16 s+3^(2+peso 16 s)*(v+3^b*n) :=
    (avanza s 16 2 _).1
  refine ⟨n,?_⟩
  rw [a,mul_add,←add_assoc,←mul_assoc,←pow_add,g]
  omega

theorem existe (p : Padre s) :
    ∃ x y, Nudo 327679 s x y ∧ iterar 16 y%4=0 := by
  obtain ⟨u,_,v,i,q⟩ := sale padre p
  obtain ⟨n,h⟩ := ajuste p i
  exact ⟨_,_,q n,h⟩

theorem resto (p : En 327679 x) : iterar 16 x%387420489=215233604 := by
  have a : iterar 16 (P 327679 (x/589824))=iterar 16 327679+3^(2+peso 16 327679)*(x/589824) :=
    (avanza 327679 16 2 _).1
  rw [origen p,a,show iterar 16 327679=215233604 by decide +kernel,
    show 3^(2+peso 16 327679)=387420489 by decide +kernel,Nat.add_mul_mod_self_left]

theorem falta (p : Nudo 327679 s x y) (a : Cita r s 14 z y) : False := by
  have g := resto p.1
  have b : z%9=8 := by
    rcases CodexBDosLecturas.dos p a with i|i <;> rw [V] at i <;> omega
  have := CodexBOrdenDeEntradas.restos a.1
  omega

theorem falta28 (p : Nudo 327679 s x y) (a : Nudo r s z (y+589824*salto)) : False := by
  obtain ⟨i,u,v⟩ := CodexBRestosDeEntrada.clave p
  obtain ⟨j,w,q⟩ := CodexBRestosDeEntrada.clave a
  have g := resto p.1
  rw [V] at v
  rw [V,salto] at q
  have e : iterar 16 z=iterar 16 x+2^127*3^17 := by omega
  apply CodexBUltimoTrito.imposible a.1
  rw [e,Nat.add_mod,g]
  decide

end CodexBDesde327679
#print axioms CodexBDesde327679.padre
#print axioms CodexBDesde327679.existe
#print axioms CodexBDesde327679.resto
#print axioms CodexBDesde327679.falta
#print axioms CodexBDesde327679.falta28
