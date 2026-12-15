/- Límite físico para el adelanto estricto a plazo mínimo. -/
import RetornoCuatro
import VentanaFisica
import Simultanea
namespace Franjas.Reloj
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Cuarta Umbral
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 10000

open Una

theorem antes {n i : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 (i+4))
    (e : Primera n i) : ¬Simultanea.Primera n i := by
  intro v
  obtain ⟨j,m,b,_,jh,g,_,m0,u,_,w,_,f⟩ := prefijoUno hn l
  have ij : i≤j := by
    apply Nat.le_of_not_lt
    intro r
    apply e.2 j r
    have fw := f (n/2^j)
    rw [Nat.mod_add_div] at fw
    have z := Nat.mul_le_mul_right (n/2^j) (by omega : b≤2^j)
    have eq := Nat.mod_add_div n (2^j)
    exact ⟨j,Nat.le_refl _,1,by have := g.1; omega,_,by omega,by omega,fw⟩
  have ji : j=i := by omega
  subst j
  obtain ⟨q,y,_⟩ := g.2.1
  have r := (Simultanea.finalUno hn l (by omega) v).2.1
  unfold Simultanea.Nueva posicion at r
  simp only [q,show iterar i (n+1)-3*iterar i n=2 by omega] at r
  simp [Simultanea.senal] at r

theorem desfase {n u : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 4827)
    (a : u≤4823) (p : PrimeraCuatro n u) (e : Primera n 4823) : u+354≤4823 := by
  apply Nat.le_of_not_lt
  intro cerca
  have a : u<4823 := Nat.lt_of_le_of_ne a fun eq => antes (i:=4823) hn l e
    ⟨e.1,by rw [← eq]; exact p.2⟩
  have no := e.2 u a
  obtain ⟨s,t,_,f⟩ := adelanto hn l (by omega) p no
  have r : iterar u n%3=2 := by omega
  have v := (ventana (i:=4823) (j:=u) hn l (by decide) (by decide) e.2
    (by omega) (by omega) (by omega)).2 r no
  have eq := Retorno.unica (h:=u) (p:=peso u n) (by omega) a ⟨v,s⟩
  exact e.2 (u+18) (by omega) (f (by omega)).2

#print axioms antes
#print axioms desfase
end Franjas.Reloj
