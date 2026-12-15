/- El origen ya está fijado. Su propia racha decide la fecha, y el resto
   de la salida escoge el menor. -/
import FamiliaTardia
namespace RamaImpar.Tardia
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 4900000
set_option maxRecDepth 16000
attribute [local irreducible] iterar peso T

def Primera (n H : Nat) : Prop := Directa n H ∧ ∀ h, h<H → ¬Directa n h

def lado (t : Nat) := 7165977+14348907*t

theorem cociente (t : Nat) : iterar 21 (origen t)+1=3*lado t ∧
    lado t≤origen t ∧ 2≤lado t := by
  rw [(sitios t).2.2.2]
  unfold origen lado
  omega

theorem izquierda {t s z : Nat} (a : lado t=2^s*z)
    (b : (3^s*z)%4=3) :
    lado t-1<origen t ∧ Alcanza (23+s) (peso (23+s) (origen t)+2)
      (iterar (23+s) (origen t)) (lado t-1) (s+2) := by
  obtain ⟨x,y,u⟩ := cociente t
  have e : lado t-1+1=2^s*z := by omega
  have d : iterar 21 (origen t)+1=2^s*(3*z) := by rw [Nat.mul_left_comm,←a,x]
  have f := unos d
  rw [Nat.mul_left_comm] at f
  have g := unos e
  have l := gemelos b
  have v := pesoUnos (show 2^s∣_ from ⟨z,e⟩)
  have w := (divide (show 2^s∣_ from ⟨3*z,d⟩)).1
  refine ⟨by omega,?_⟩
  unfold Alcanza
  rw [show 23+s=21+s+2 by omega,Salidas.sumar,sumaPesos,Salidas.sumar (21+s),
      sumaPesos (21+s),w,v,Salidas.sumar 21,
      show iterar s (lado t-1)=3^s*z-1 by omega,
      show iterar s (iterar 21 (origen t))=3*(3^s*z)-1 by omega,l.1,l.2]
  refine ⟨rfl,by omega,?_⟩
  rw [show 14+s+peso 2 (3*(3^s*z)-1)+2-(s+(1+peso 2 (3*(3^s*z)-1)))=15 by omega,
      Nat.pow_add 2 s 2,Nat.pow_add 2 (21+s) 2,Nat.pow_add 2 21 s]
  omega

theorem excluye {t s z : Nat} (a : lado t=2^s*z) (o : z%2=1)
    {h : Nat} (l : h<23+s) : ¬Directa (origen t) h := by
  have d : iterar 21 (origen t)+1=2^s*(3*z) := by
    rw [Nat.mul_left_comm,←a,(cociente t).1]
  have u : 2^s∣iterar 21 (origen t)+1 := ⟨3*z,d⟩
  have f := unos d
  rw [Nat.mul_left_comm,←Salidas.sumar] at f
  have impar : (3^s*z)%2=1 := by rw [Nat.mul_mod,imparTres,o]
  have par : iterar (21+s) (origen t)%2=0 := by omega
  have v : 2*iterar (21+s+1) (origen t)=iterar (21+s) (origen t) := by
    rw [(ultimo _ _).1,T,if_pos par]
    omega
  have w : peso (21+s+1) (origen t)+2=16+s := by
    rw [(ultimo _ _).2,par,(divide u).1]; omega
  intro g
  obtain ⟨m,j,p,c⟩ := directaOrigen (prolonga g (show h≤21+s+1 by omega))
  rw [w] at c
  obtain ⟨i,_,r⟩ := soloPar c (coste s) (by omega)
  rw [v] at r
  have := (cualquierRacha u).1 _ _ r
  omega

theorem reloj {t s z : Nat} (a : lado t=2^s*z) (o : z%2=1) :
    Primera (origen t) (23+s) ∧
    (((3^s*z)%4=3 ∧ lado t-1<origen t ∧
        Alcanza (23+s) (peso (23+s) (origen t)+2) (iterar (23+s) (origen t))
          (lado t-1) (s+2)) ∨
     ((3^s*z)%4=1 ∧ ∀ m j, m<origen t →
        Alcanza (23+s) (peso (23+s) (origen t)+2) (iterar (23+s) (origen t)) m j →
        9*m=8*origen t+7 ∧ j=23+s+3)) := by
  by_cases b : (3^s*z)%4=3
  · have l := izquierda a b
    have v := (cociente t).2.2
    have g : Directa (origen t) (23+s) := daDirecta ⟨_,_,by omega,l.1,l.2⟩
    exact ⟨⟨g,fun _ h => excluye a o h⟩,Or.inl ⟨b,l⟩⟩
  have impar : (3^s*z)%2=1 := by rw [Nat.mul_mod,imparTres,o]
  have d : iterar 21 (origen t)+1=2^s*(3*z) := by
    rw [Nat.mul_left_comm,←a,(cociente t).1]
  have f := unos d
  rw [Nat.mul_left_comm,←Salidas.sumar] at f
  have u : Salida t s (iterar (21+s) (origen t)/4) := ⟨⟨3*z,d⟩,by omega⟩
  exact ⟨⟨(primerEnlace u).1,fun _ h => antes u h⟩,Or.inr ⟨by omega,(primerEnlace u).2⟩⟩

theorem cadaIndice (t : Nat) :
    ∃ s z, lado t=2^s*z ∧ z%2=1 ∧ Primera (origen t) (23+s) := by
  obtain ⟨s,z,a,o⟩ := Cimas.quita (show 0<lado t by unfold lado; omega)
  exact ⟨s,z,a,o,(reloj a o).1⟩

#print axioms izquierda
#print axioms excluye
#print axioms reloj
#print axioms cadaIndice
end RamaImpar.Tardia
