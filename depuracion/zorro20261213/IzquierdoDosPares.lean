/- Deshacer el segundo par y, si el coste descarta el reloj cero,
   deshacer también el primero. -/
import IzquierdoRacha
namespace RamaImpar.Dos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3400000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

theorem vuelvePar {n h y p : Nat} (g : 9*2^(h+1)<3^p) (u : y%3=1) :
    Listo n (h+1) p y ↔ Listo n h p (2*y) := by
  refine ⟨fuerzaPar g u,fun d => ?_⟩
  have f := sigueListo d 1
  rwa [show iterar 1 (2*y)=y by simp [iterar,T],
       show peso 1 (2*y)=0 by simp [peso],Nat.add_zero p] at f

theorem dosPares {n h z : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (n0 : 0<n) (a : Separados n (h+1)) (b : 16≤h) (u : iterar h n%4=0)
    (x : iterar h n+1=3*z) (d : z%3=0) (g : 6*2^h<3^peso h n) :
    Directa n (h+2) ↔ Listo n h (peso h n+1) (z-1) := by
  have r : 2*iterar (h+1) n=iterar h n := by
    rw [(ultimo h n).1]
    rcases marcha (iterar h n) with ⟨_,_⟩|⟨_,_⟩ <;> omega
  have w : peso (h+1) n=peso h n := by rw [(ultimo h n).2]; omega
  have c : 9*2^(h+1)<3^(peso h n+1) := by rw [Nat.pow_succ,Nat.pow_succ]; omega
  rw [(terminaPP p a b (by omega) (by omega) n0).2,w,vuelvePar c (by omega),
      show 2*(iterar (h+1) n/3)=z-1 by omega]

theorem soloImpares {n s q : Nat} (x : iterar 16 n+1=2^s*q) (s0 : 0<s) :
    Separados n (16+s+1) := by
  intro i b l u
  have r : ∀ j, 16≤j → j<16+s → iterar j n%2=1 := by
    intro j t c
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t
    rw [Salidas.sumar]
    exact (racha _ _).mpr ⟨q,x⟩ k (by omega)
  by_cases f : i<16+s
  · have := r i b f; omega
  refine ⟨by omega,?_⟩
  intro j v e w
  have := r j v (by omega)
  omega

theorem margenSeis {w : Nat} (b : 11≤w) (s : Nat) (l : 2≤s) :
    6*2^(16+s)<3^(w+s) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
  induction t with
  | zero =>
    have := Nat.pow_le_pow_right (n:=3) (by decide) (show 13≤w+(2+0) by omega)
    omega
  | succ t ih =>
    rw [←Nat.add_assoc 2 t,←Nat.add_assoc 16,←Nat.add_assoc w,Nat.pow_succ,Nat.pow_succ 3]
    omega

theorem dosParesRacha {n L q : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (n0 : 0<n) (c : tresVecinos (n%589824)=true) (l : 1≤L)
    (x : iterar 16 n+1=2^(L+1)*q) (u : iterar (16+(L+1)) n%4=0) :
    Directa n (16+(L+1)+2) ↔ Listo n 17 (peso 16 n+2) (iterar 16 n/2) := by
  have b := pesoPendiente p
  have v := unos x
  rw [←Salidas.sumar,Nat.pow_succ',Nat.mul_assoc] at v
  have t : 3^L*q%3=0 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L≠0 by omega)
    rw [Nat.pow_succ',Nat.mul_assoc]; omega
  have w : peso (16+(L+1)) n=peso 16 n+(L+1) := by
    rw [sumaPesos,pesoUnos (show 2^(L+1) ∣ iterar 16 n+1 from ⟨_,x⟩)]
  have g := margenSeis (show 11≤peso 16 n by omega) (L+1) (by omega)
  rw [dosPares p n0 (soloImpares x (by omega)) (by omega) u v t (w.symm ▸ g),w,
      show peso 16 n+(L+1)+1=peso 16 n+2+L by omega,
      show 16+(L+1)=17+L by omega]
  exact desdeDiecisiete c (by omega) x

#print axioms dosPares
#print axioms dosParesRacha
end RamaImpar.Dos
