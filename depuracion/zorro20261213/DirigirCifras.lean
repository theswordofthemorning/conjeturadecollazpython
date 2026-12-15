/- La reducción de Ratón en niveles positivos se conserva. Al llegar a
   nivel cero se cierra con dos pasos por cifra y dos pasos de base. -/
import DosPorCifra
import SieteEnClase
namespace Dirigir
open Salidas RamaImpar
set_option maxHeartbeats 1800000

theorem inicioOrdenado (r a b c : Nat) (hc : c%2=1) (hab : a≤b) (h : b<a+2^r) :
    Unir (2*r+2) a b 1 c := by
  by_cases hr : r=0
  · subst r
    rw [show b=a by omega]
    exact ⟨0,0,by decide,by decide,fun t => by simp only [Nat.one_mul]⟩
  let L := 2*r+2
  obtain ⟨x,_,v⟩ := dosPorCifra r (b-a) (by omega) (by omega)
  obtain ⟨w,u,e⟩ := hay_resto L a c (x%2^L) hc (Nat.mod_lt _ (Nat.two_pow_pos _))
  refine ⟨L,w,Nat.le_refl _,u,?_⟩
  intro t
  rw [Nat.one_mul]
  have q : (a+c*(w+2^L*t))%2^L=x%2^L := by
    rw [Nat.mul_add,Nat.mul_left_comm c (2^L),←Nat.add_assoc,Nat.add_mul_mod_self_left]
    exact e
  exact (mismaDiferencia (Y:=b+c*(w+2^L*t)) v (by omega) q).1

theorem nivelesCifras (g r : Nat) : Termina (suma g+g+(2*r+2)) (2^r) (3^g) := by
  induction g with
  | zero =>
    intro a b c hc ht
    unfold Cerca at ht
    simp only [Nat.pow_zero,Nat.one_mul] at ht
    simp only [suma,Nat.zero_add,Nat.pow_zero]
    by_cases h : a≤b
    · exact inicioOrdenado r a b c hc h (by omega)
    · exact simetria (inicioOrdenado r b a c hc (by omega) (by omega))
  | succ g ih =>
    rw [suma,Nat.pow_succ',show suma g+techo (g+1)+(g+1)+(2*r+2)=
        techo (g+1)+1+(suma g+g+(2*r+2)) by omega]
    exact preparar (by rw [Nat.pow_mod]; simp) ih _ (by rw [←Nat.pow_succ']; exact distingue (g+1) (by omega))

theorem dirigirCifras (g r a b c : Nat) (hc : c%2=1) (ht : Cerca (2^r) (3^g) a b) :
    Unir (4*g+2*r+2) a b (3^g) c :=
  ampliar (nivelesCifras g r a b c hc ht) (by have := suma_lineal g; omega)

#print axioms inicioOrdenado
#print axioms nivelesCifras
#print axioms dirigirCifras
end Dirigir
