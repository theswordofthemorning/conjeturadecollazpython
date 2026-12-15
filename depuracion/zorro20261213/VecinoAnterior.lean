/- Un visitante a una unidad por debajo puede dar F en el siguiente
   PP aunque antes no hubiese visita al centro ni terna. -/
import RachaDosPares
namespace RamaImpar.Dos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T

theorem dosDesdeMenosUno {X L q : Nat}
    (e : X+1=2^(L+1)*q) (d : 3^(L+1)*q%4=1) :
    iterar (L+1+2) (X-1)=iterar (L+1+2) X ∧
    peso (L+1+2) (X-1)=peso (L+1+2) X := by
  have h := e
  rw [Nat.pow_succ',Nat.mul_assoc] at h
  have c : iterar 1 (X-1)+1=2^L*q := by
    rw [iterar,iterar]
    unfold T
    split <;> omega
  have g : peso 1 (X-1)=0 := by simp [peso]; omega
  have x := unos e
  have v := unos c
  rw [Nat.pow_succ',Nat.mul_assoc] at x d
  have r := gemelos (show 3^L*q%4=3 by omega)
  rw [Salidas.sumar,Salidas.sumar (L+1) 2 X,sumaPesos,sumaPesos (L+1) 2 X,
      pesoUnos (show 2^(L+1) ∣ X+1 from ⟨_,e⟩),
      show iterar (L+1) X=3*(3^L*q)-1 by omega,
      show L+1=1+L by omega,Salidas.sumar 1 L,sumaPesos 1 L,g,
      pesoUnos (show 2^L ∣ iterar 1 (X-1)+1 from ⟨_,c⟩),
      show iterar L (iterar 1 (X-1))=3^L*q-1 by omega]
  exact ⟨r.1,by have := r.2; omega⟩

theorem cierraDesdeVecino {n h L q : Nat}
    (v : Listo n h (peso h n+2) (iterar h n-1))
    (e : iterar h n+1=2^(L+1)*q) (d : 3^(L+1)*q%4=1) :
    Directa n (h+(L+1+2)) := by
  have f := dosDesdeMenosUno e d
  have z := sigueListo v (L+1+2)
  apply daDirecta
  rw [Salidas.sumar,sumaPesos]
  rwa [f.1,f.2,show peso h n+2+peso (L+1+2) (iterar h n)=
      peso h n+peso (L+1+2) (iterar h n)+2 by omega] at z

theorem vecinoTreintaDos (t : Nat) :
    let n := 2854174111+2^32*t
    let m := 2408209407+3623878656*t
    m<n ∧ iterar 27 m+1=iterar 32 n ∧
    Listo n 32 (peso 32 n+2) (iterar 32 n-1) := by
  dsimp only
  have a := alzar 32 2854174111 t
  rw [show iterar 32 2854174111=20853944120 by decide +kernel,
      show peso 32 2854174111=22 by decide +kernel] at a
  have b := alzar 27 2408209407 (27*t)
  rw [show iterar 27 2408209407=20853944119 by decide +kernel,
      show peso 27 2408209407=19 by decide +kernel,
      show 2^27*(27*t)=3623878656*t by omega] at b
  refine ⟨by omega,by omega,2408209407+3623878656*t,27,by omega,by omega,?_⟩
  · unfold Alcanza
    rw [a.2,b.2]
    exact ⟨by omega,by decide,by decide⟩

#print axioms dosDesdeMenosUno
#print axioms cierraDesdeVecino
#print axioms vecinoTreintaDos
end RamaImpar.Dos
