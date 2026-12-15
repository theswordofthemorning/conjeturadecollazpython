/- Gatas y Ratón. Tamaño físico garantizado en la primera fecha. -/
import CotaFisica
namespace Franjas.Fisica
open Salidas Reinicios AlturaVecinas Capas Plazos Cuarta Escala Simultanea
set_option maxHeartbeats 4000000

def Pequena (n i J : Nat) :=
  ∃ j≤J, j≤i ∧ ∃ u, 0<u ∧ u<n ∧ iterar j u=iterar i n ∧ 512*u+951≤459*n ∧
    j≤5 ∧ 512*2^j*iterar i n≤459*3^peso j u*n

theorem deCuatro {n i J : Nat} (a : 4≤J) (b : 4≤i)
    (t : iterar i n%81=47) (r : 24576*iterar i n+41703≤37179*n) :
    Pequena n i J := by
  let s := iterar i n/27
  refine ⟨4,a,b,16*s+11,by omega,by omega,?_,by omega,by decide,?_⟩
  · rw [Franjas.cuatro]; omega
  have p := (alzar 4 11 s).2
  rw [show 11+2^4*s=16*s+11 by omega,show peso 4 11=3 by decide] at p
  rw [p]; omega

theorem primera {n h i J : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (u : 4≤J) (b : J≤15) (v : Visita n i J)
    (e : ∀ j<i, ¬Visita n j J) : Pequena n i J := by
  have r := (residuo hn l).2.1
  by_cases y : Visita n i 4
  · have ant : ∀ j<i, ¬Visita n j 4 := fun j g t => e j g (subir u t)
    by_cases s : Visita n i 1
    · obtain ⟨d,_,t,lim,p|p⟩ := finalUno hn l a ⟨s,ant⟩
      · let k := iterar i n/3
        refine ⟨1,by omega,by omega,2*k+1,by omega,by omega,?_,by omega,by decide,?_⟩
        · rw [Simultanea.uno]; omega
        have z := (alzar 1 1 k).2
        rw [show 1+2^1*k=2*k+1 by omega,show peso 1 1=1 by decide] at z
        rw [z]; omega
      exact deCuatro u (by omega) p (by omega)
    obtain ⟨k,hk,g,f,c,_⟩ := necesaria hn l a s y
    have ki : k=i := Nat.le_antisymm hk (Nat.le_of_not_lt fun p =>
      ant k p (desdeMarca (Nat.le_refl k) c))
    subst k
    exact deCuatro u (by have := g.1; omega) f.2.1 (hasta hn l a s g f.2.1)
  have d : 5≤J := by
    by_cases w : J=4
    · subst J; exact (y v).elim
    omega
  have g : Quinto.Adelanto n i := ⟨(primerasVisitas hn l a).2.mpr (subir b v),y,
    fun j t z => e j t (subir d z)⟩
  obtain ⟨p,_,t,w⟩ := Quinto.firma hn l a g
  simp [Quinto.nuevo] at t
  let k := iterar i n/81
  refine ⟨5,d,by omega,32*k+7,by omega,by omega,?_,by omega,by decide,?_⟩
  · rw [Cinco.cinco]; omega
  have z := (alzar 5 7 k).2
  rw [show 7+2^5*k=32*k+7 by omega,show peso 5 7=4 by decide] at z
  rw [z]; omega

#print axioms deCuatro
#print axioms primera

end Franjas.Fisica
