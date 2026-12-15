/- Un prefijo bastante largo para los dos modos de la primera visita. -/
import Simultanea
namespace Franjas.Simultanea
open Salidas Reinicios AlturaVecinas Capas Plazos Cuarta
set_option maxHeartbeats 6000000

theorem distintos {n h r w i j k : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (e : Primera n i) (reg : Regresa n n (n+1) 0 0 r)
    (g : Punto n w) (u : w<r) (v : i≤w) (p : 21≤j) (q : j<k) (b : k≤i)
    (f : filaEn n j=filaEn n k)
    (x : iterar j (n%2^i)=iterar k (n%2^i)) : False := by
  have s := (residuo hn l).2.1
  have tam : 500≤n := by omega
  suffices t : ∀ d, ∀ y z, 21≤y → y<z → z+d=i → filaEn n y=filaEn n z →
      iterar y (n%2^i)=iterar z (n%2^i) → False from
    t (i-k) j k p q (by omega) f x
  intro d
  induction d with
  | zero =>
    intro y z hy hz hi mat eq
    rw [show z=i by omega] at mat eq
    have tr := Quinto.igual s hy (by omega : y≤i)
    rw [eq,Quinto.igual s (by omega : 21≤i) (Nat.le_refl i)] at tr
    have t : iterar y n%81=iterar i n%81 := by omega
    apply noVista (previa hn l a e hy (by omega))
    have o := (finalUno hn l a e).2.1
    change senal (filaEn n y).1 (filaEn n y).2.1 (iterar y n%81)=true
    rw [mat,t]
    exact o
  | succ d ih =>
    intro y z hy hz hi mat eq
    apply ih (y+1) (z+1) (by omega) (by omega) (by omega)
    · rw [(Franjas.pasar tam reg g u hy (by omega)).2,
          (Franjas.pasar (j:=z) tam reg g u (by omega) (by omega)).2,
          mismoBit (i:=i) (by omega : y<i),mismoBit (i:=i) (by omega : z<i),mat,eq]
    · rw [(ultimo y _).1,(ultimo z _).1,eq]

#print axioms distintos
end Franjas.Simultanea
