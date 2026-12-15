/- Interfaz entre los recuentos finitos de ventanas y la visita física.
   No se incluyen en este archivo el cómputo del cupo ni las fracciones vecinas. -/
import FranjaResto
namespace Franjas.Cuenta
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Umbral
set_option maxHeartbeats 6000000

def PendienteEn (n j b : Nat) :=
  b*2^j≤16*3^peso j n ∧ 16*3^peso j n<(b+1)*2^j

def Cupo (n r L N : Nat) :=
  ∃ f : Nat → Nat, (∀ j≤N, f j<N) ∧
    ∀ j k, j<k → k≤N → f j=f k →
      (∃ b≤135, PendienteEn n (21+j) b ∧ PendienteEn n (21+k) b) ∧
      iterar (21+j) r%81=iterar (21+k) r%81 ∧
      Coincide L (iterar (21+j) r) (iterar (21+k) r)

theorem codificar {n h i L N : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (hi : i≤h) (t : N+L+21<i) (r0 : 0<n%2^i)
    (h1 : n%2^i≤1024*2^L) (h2 : 256*(N+21)≤n%2^i)
    (p : Cupo n (n%2^i) L N) : Codifica (n%2^i) N := by
  obtain ⟨f,u,z⟩ := p
  have guarda (j b : Nat) (a : j≤N) (e : PendienteEn n (21+j) b) :
      Franja (n%2^i) b (iterar (21+j) (n%2^i)) := by
    have w := (levantarHasta (n:=n) (i:=i) (j:=21+j) (by omega)).2
    unfold PendienteEn at e
    rw [w] at e
    exact altura r0 (fun k v => suelo hn (by omega) (l.1 _ (by omega)).1)
      (by omega) e.1 e.2
  refine ⟨f,u,?_⟩
  intro j k a b c
  obtain ⟨⟨m,v,d,e⟩,s,g⟩ := z j k a b c
  exact recuperar h1 v (guarda j m (by omega) d) (guarda k m b e) s g

def Distancias (i r K : Nat) :=
  ∀ q a, 0<q → q≤i → q≤K → 3^a<2^q →
    ∃ G, (G+1)*3^a≤G*2^q ∧ 2*(q+1)*(G+1)<9*r

theorem transferencia {n h i L N : Nat} (hn : 0<n)
    (l : Llega n n (n+1) 0 0 h) (a : i≤h) (e : Primera n i)
    (tope : n%2^i≤1024*2^L) (antes : 256*(N+21)≤n%2^i)
    (cap : N+L+21<i → Cupo n (n%2^i) L N)
    (sep : Distancias i (n%2^i) (N+L+21)) : Afin n i 1 := by
  apply Classical.byContradiction
  intro sin
  have r0 : 0<n%2^i := by omega
  obtain ⟨q,b,v,u,c,d,g⟩ := acotar hn l a e sin r0
    (fun t => codificar hn l a t r0 tope antes (cap t))
  obtain ⟨G,w,s⟩ := sep q u c b v d
  exact Nat.not_le_of_gt s (g G w)

theorem tamano {n h i : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (e : Primera n i) (sin : ¬Afin n i 1) :
    1617916032<i ∧ 2^i≤n ∧ 6000000000000000000≤n%2^i := by
  have z : 1617916032<i := Nat.lt_of_not_ge fun k =>
    sin ((equivalencia hn l a k (by decide)).mpr e.1)
  refine ⟨z,?_,Nat.le_trans (base hn l (by omega) (e.2 72 (by omega))) (masCifras (by omega))⟩
  obtain ⟨m,b,y⟩ := linea hn l a e
  have no := fun v => sin ((exacto hn l a e y).mpr v)
  have c := (Umbral.datos hn l a e).2.2
  have t := y.2.2.2.2.1
  apply Nat.le_of_not_lt
  intro u
  rw [Nat.mod_eq_of_lt u] at t no
  exact no (by omega)

#print axioms codificar
#print axioms transferencia
#print axioms tamano
end Franjas.Cuenta
