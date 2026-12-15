/- Sobre la progresión de los tres sitios, la obstrucción al centro
   se mantiene L pasos de entrada impar. -/
import RigidezDemora
import RamaFinal
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
attribute [local irreducible] iterar peso T

theorem excluir29 {n x s q m J p L : Nat}
    (hs : 109≤s) (hp : 13≤p) (cx : x+1=3^s*q)
    (base : Cerrada n (16+s) (p+s) x)
    (a : (x+1)%2^29=474728107) (r : 2^L ∣ iterar 29 x+1)
    (al : Alcanza (16+s+(29+L)) (p+s+peso (29+L) x) (iterar (29+L) x) m J) :
    m=n := by
  have fu : peso (29+L) x=6+L := by
    rw [sumaPesos,pesoUnos r,(conserva29 a (by decide)).1,sitio29.1]
  obtain ⟨j,rfl,g⟩ := rigidez hp (by omega) cx al
  let v := peso (29+L) (iterar j m)
  let u := peso (29+L) x
  have valor : u=6+L := fu
  let b := s+u-v
  have z : iterar j m+1=3^b*q := g.1
  have y : Alcanza (16+s) (p+b) (iterar j m) m j := by
    have t : Alcanza (16+s) (p+b) (3^b*q-1) m j := g.2
    rwa [← z,Nat.add_sub_cancel] at t
  have lim := cabe (j:=0) (h:=16+s) y.2.1 (by simpa using y.2.2)
  have uv : v≤29+L := cantidad _ _
  let i := s+6-b
  have h1 : i+b=6+s := by unfold i; omega
  have h2 : v+6=u+i := by unfold i b; omega
  have ec : 3^i*(iterar j m+1)=3^6*(x+1) := by
    rw [cx,z,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,h1]
  have e := al.1
  rw [Salidas.sumar j] at e
  rcases firmaObliga a ec r e.symm h2 with t|t
  · have k : b=s+1 := by omega
    rw [k,Nat.pow_succ',Nat.mul_assoc,← cx] at z
    rw [k,← Nat.add_assoc p s 1,show iterar j m=3*x+2 by omega] at y
    exact (base.2 _ _ y).elim
  · have k : b=s := by omega
    rw [k,←cx] at z
    rw [k,show iterar j m=x by omega] at y
    exact (base.1 m _ y).1

theorem pesoPendiente {n : Nat} (a : n%589824 ∈ QuinceMenos.pendientes) :
    13≤peso 16 n+2 := by
  have h := List.all_eq_true.mp completas _ a
  simp only [hoja,Bool.and_eq_true,decide_eq_true_eq] at h
  have t := (alzarNueve 16 (n%589824) (n/589824)).2
  rw [show 9*2^16=589824 by decide,Nat.mod_add_div] at t
  rw [t]
  exact h.1

theorem directa29 {n s d q t L m J : Nat} (a : n%589824 ∈ QuinceMenos.pendientes)
    (hs : 109≤s) (sd : s=9+d)
    (x : iterar 16 n+1=2^s*q) (b : 3^d*q=288248217+2^29*t)
    (r : 2^L ∣ 7703991+3^15*t)
    (al : Alcanza (16+s+(29+L)) (peso (16+s+(29+L)) n+2)
      (iterar (16+s+(29+L)) n) m J) : m=n := by
  have u := unos x
  rw [←Salidas.sumar] at u
  have v : (iterar (16+s) n+1)%2^29=474728107 := by
    rw [u,sd,Nat.pow_add,Nat.mul_assoc,b]
    omega
  have w : 2^L ∣ iterar 29 (iterar (16+s) n)+1 := by
    have g := u
    rw [sd,Nat.pow_add,Nat.mul_assoc] at g
    rw [sd,show iterar (16+(9+d)) n=3^9*(3^d*q)-1 by omega,(terna29 b).2.1]
    exact r
  have p : peso (16+s) n+2=peso 16 n+2+s := by
    rw [sumaPesos,pesoUnos (show 2^s ∣ iterar 16 n+1 from ⟨q,x⟩)]
    omega
  have base := cerradaRatón (s:=s-2) a (by rw [show 2+(s-2)=s by omega]; exact ⟨q,x⟩)
  rw [show 18+(s-2)=16+s by omega,p] at base
  rw [Salidas.sumar (16+s),sumaPesos (16+s),
      show peso (16+s) n+peso (29+L) (iterar (16+s) n)+2=
        peso 16 n+2+s+peso (29+L) (iterar (16+s) n) by omega] at al
  exact excluir29 hs (pesoPendiente a) u base v w al

#print axioms excluir29
#print axioms pesoPendiente
#print axioms directa29
end RamaImpar
