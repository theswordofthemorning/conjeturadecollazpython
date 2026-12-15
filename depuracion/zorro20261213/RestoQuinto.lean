/- El resto que hace posible el quinto paso no apareció antes.
   Inyectar las ventanas de 18 entradas hasta esa fecha, sin esperar
   a la marca posterior con visitante de cuatro. -/
import FirmaQuinto
namespace Franjas.Quinto
open Salidas Reinicios AlturaVecinas Capas
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem igual {n i j : Nat} (e : n%2097152=1989627) (a : 21≤j) (b : j≤i) :
    iterar j (n%2^i)%6561=iterar j n%6561 := by
  have p := (Escala.levantar (n:=n) (i:=21)).2
  rw [show 2^21=2097152 by decide,e,show peso 21 1989627=14 by decide] at p
  have := pesoCrece (n:=n) a
  obtain ⟨x,u⟩ := levantarHasta (n:=n) b
  rw [show peso j (n%2^i)=8+(peso j (n%2^i)-8) by omega,Nat.pow_add,Nat.mul_assoc] at x
  omega

theorem sinRepetir {n h i j k : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (e : Adelanto n i) (p : 21≤j) (q : j<k) (w : k≤i) :
    iterar j (n%2^i)≠iterar k (n%2^i) := by
  intro b
  have y := congrArg (iterar (i-k)) b
  rw [←sumar,←sumar,Nat.add_sub_of_le w] at y
  have r := (residuo hn l).2.1
  have f := (firma hn l a e).2.2.1
  have t := igual (i:=i) r (by omega : 21≤j+(i-k)) (by omega)
  rw [y,igual r (by omega : 21≤i) (Nat.le_refl i)] at t
  apply sinFirma hn l a e (by omega : 21≤j+(i-k)) (by omega)
  rw [←t]
  exact f

theorem ventana {n r w i j k : Nat} (hn : 500≤n) (l : Regresa n n (n+1) 0 0 r)
    (g : Punto n w) (u : w<r) (v : i≤w) (a : 21≤j) (b : j+k<i) :
    Admite k (filaEn n j) (iterar j (n%2^i)) := by
  induction k generalizing j with
  | zero => exact (antesMarca g a (by omega)).1
  | succ k ih =>
    obtain ⟨p,q⟩ := Franjas.pasar hn l g u a (by omega)
    rw [mismoBit (i:=i) (by omega : j<i)] at p q
    refine ⟨(antesMarca g a (by omega)).1,p,?_⟩
    rw [←q,←(ultimo j (n%2^i)).1]
    exact ih (by omega) (by omega)

theorem longitudQuinto {n h i : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (e : Adelanto n i) : 5*i<n%2^i := by
  obtain ⟨y,v,z,_,reg⟩ := hastaRetorno hn l
  obtain ⟨w,m,hw,g,pos,c,_,f,_⟩ := visitaVuelta y z reg
  have iw : i<w := by
    apply Nat.lt_of_not_ge
    intro p
    exact e.2.1 ⟨w,p,4,by have := g.1; omega,m,pos,by omega,f⟩
  let r := n%2^i
  have u := (residuo hn l).2.1
  have d : 1989627≤r := Escala.minimo u (Nat.le_of_lt (firma hn l a e).1)
  have win (j : Nat) (b : 21≤j) (t : j+18<i) :=
    ventana (by omega) reg g hw (Nat.le_of_lt iw) b t
  apply Classical.byContradiction
  intro neg
  change ¬5*i<r at neg
  let code := fun j => codigo (filaEn n (21+j)) (iterar (21+j) r)
  have cota : ∀ j<r/5-39, code j < 77317*(10*r/7077888+1) := by
    intro j hj
    have t : 21+j+18<i := by omega
    have x := escalar hn (Una.cociente81 (i:=i) (j:=21+j) l a (by omega))
      (l.1 (21+j) (by omega)).2.1
    have b : iterar (21+j) r≤10*r := by unfold r at *; omega
    have s := rango (win (21+j) (by omega) t)
    unfold code codigo
    unfold r at *
    omega
  have iny : ∀ j k, j<k → k<r/5-39 → code j≠code k := by
    intro j k hj hk eq
    have x := lectura (win (21+j) (by omega) (by omega)) (win (21+k) (by omega) (by omega))
      (mismoResto u (by omega) (by omega)) (mismoResto u (by omega) (by omega)) eq
    exact sinRepetir hn l a e (by omega : 21≤21+j) (by omega : 21+j<21+k) (by omega) x.2
  have := palomar code cota iny
  omega

theorem alturaQuinto {n h i : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (e : Adelanto n i) : 32*iterar i (n%2^i)<81*(n%2^i) := by
  have g := (firma hn l a e).2.2.2
  have b := escalar hn (Una.cociente81 (i:=i) (j:=i) l a (Nat.le_refl i)) g
  have := longitudQuinto hn l a e
  omega

#print axioms sinRepetir
#print axioms longitudQuinto
#print axioms alturaQuinto
