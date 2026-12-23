import CodexBIgualdadDeFilas
import CodexBCualquierProgresion
import CodexBAlturasCerradas

/- Codex B · Con vector conocido (2,1), pedir que la V se produzca
   también a la misma fecha detecta exactamente la llegada a uno.
   La igualdad de pesos en la nueva V viene dada de forma automática. -/
namespace CodexBBorrarDosFechas
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBEncuentroDieciseis (viajero grande continua)
open IgualdadIdentitaria (Identicos Collatz llega_a_1_iff identicos_trans)
open CodexBCartografia
open CodexBIgualdadDeFilas (coincide mismaFila)
open CodexBAlturasCerradas (igual_primero)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y z d i j a M : ℕ}

def mismaFecha (x y : ℕ) := ∃ i, iterar i x = iterar i y

theorem dos (p : 0<z) (e : iterar 2 z=z) : z=1 ∨ z=2 := by
  rw [iterar,iterar,iterar] at e
  unfold T at e
  split_ifs at e <;> omega

theorem borra (p : 0<x) (e : iterar (d+2) y = iterar d x)
    (f : mismaFecha x y) : Identicos x 1 := by
  obtain ⟨i,g⟩ := f
  have r := continua e i
  rw [show d+2+i = i+(d+2) by omega,show d+i = i+d by omega,sumar,←g,←sumar,
    ←Nat.add_assoc,sumar (i+d) 2] at r
  apply (igual_primero _).mpr
  rcases dos (CodexBCopiasEnProgresion.positivo p _) r with b|b
  · exact ⟨_,b⟩
  exact ⟨i+d+1,by rw [sumar,b];decide +kernel⟩

theorem ajusta (e : anota y (d+2) x d (2,1)) (h : Identicos x 1) :
    coincide x y := by
  obtain ⟨i,f⟩ := (igual_primero _).mp h
  have m : anota x (i+2) x i (2,1) := by
    refine ⟨by rw [sumar,f];decide +kernel,?_⟩
    rw [suma,add_sub_cancel_left,f]
    decide +kernel
  have g := triangula e (inversa m)
  rw [add_neg_cancel] at g
  exact CodexBIgualdadDeFilas.gira (CodexBIgualdadDeFilas.cero.mp ⟨_,_,g⟩)

theorem exacta (p : 0<x) (e : anota y (d+2) x d (2,1)) :
    (mismaFecha x y ↔ Identicos x 1) ∧ (coincide x y ↔ Identicos x 1) := by
  have l : coincide x y → mismaFecha x y := fun ⟨i,t,_⟩=>⟨i,t⟩
  exact ⟨⟨borra p e.1,fun h=>l (ajusta e h)⟩,⟨fun g=>borra p e.1 (l g),ajusta e⟩⟩

theorem mapa (p : viajero x) (q : viajero y) (e : anota y (d+2) x d (2,1)) :
    mismaFila x y ↔ Identicos x 1 :=
  (CodexBIgualdadDeFilas.exacta p q).trans (exacta (by have := grande p;omega) e).2

theorem universal (p : 0<a) (t : 0<M) :
    Collatz ↔ ∀ n, Identicos (a+M*n) 1 := by
  constructor
  · exact fun g n=>(llega_a_1_iff _).mp (g _ (by omega))
  intro g
  apply CodexBSumidero159.collatz.mpr
  intro w q
  obtain ⟨n,j,_,_,v⟩ := CodexBCualquierProgresion.alcanza t
    (CodexBUmbralDeVentanas.despues q (by decide : 0<1)) a 0 0
  have f : Identicos w (a+M*n) := (CodexBIdentidad.shortcut _ _).mpr ⟨1,j,v.symm⟩
  have h := (CodexBSumidero159.llegada (by have := grande q;omega : 0<w)).mp (identicos_trans f (g n))
  rwa [(CodexBEntradaDeTodos.ganador (CodexBVisitaElegida.cero q)).1] at h

end CodexBBorrarDosFechas
#print axioms CodexBBorrarDosFechas.dos
#print axioms CodexBBorrarDosFechas.borra
#print axioms CodexBBorrarDosFechas.ajusta
#print axioms CodexBBorrarDosFechas.exacta
#print axioms CodexBBorrarDosFechas.mapa
#print axioms CodexBBorrarDosFechas.universal
