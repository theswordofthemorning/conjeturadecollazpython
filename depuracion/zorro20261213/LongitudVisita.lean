/- En la primera visita de cuatro a quince, el representante mínimo
   domina a la fecha incluso cuando ésta no está acotada. -/
import VentanaLarga
namespace Franjas.VentanaLarga
open Salidas Reinicios AlturaVecinas Capas Plazos Cuarta Simultanea
set_option maxHeartbeats 7000000

theorem sinChoque {n h r w i j k J : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (u : 4≤J) (b : J≤15) (v : Visita n i J) (e : ∀ j<i, ¬Visita n j J)
    (reg : Regresa n n (n+1) 0 0 r) (g : Punto n w) (p : w<r) (q : i≤w)
    (s : 21≤j) (t : j<k) (d : k≤i) (f : filaEn n j=filaEn n k)
    (x : iterar j (n%2^i)=iterar k (n%2^i)) : False := by
  have z (y : Nat) (o : y<i) : ¬Visita n y 4 := fun c => e y o (subir u c)
  by_cases m : Visita n i 1
  · exact Simultanea.distintos hn l a ⟨m,z⟩ reg g p q s t d f x
  by_cases c : Visita n i 4
  · obtain ⟨y,hj,g',_,_,_⟩ := necesaria hn l a m c
    have yw : w≤y := Nat.le_of_not_lt fun z =>
      (g.2.2.2 y (by have := g'.1; omega) z).2.2 g'.2.1
    have wi : w=i := by omega
    subst w
    have := (residuo hn l).2.1
    exact Franjas.distintos (by omega) reg g p s t d f x
  have j5 : 5≤J := by
    by_cases y : J=4
    · subst J; exact (c v).elim
    omega
  have adv : Quinto.Adelanto n i := ⟨(primerasVisitas hn l a).2.mpr (subir b v),c,
    fun y o r => e y o (subir j5 r)⟩
  exact Quinto.sinRepetir hn l a adv s t d x

theorem aritmetica {r : Nat} (tam : 6000000000000000000≤r)
    (p : r/1000000-81≤1923569466880*(10*r/31128880624384868352+1)) :
    False := by omega

theorem millon {n h i J : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (u : 4≤J) (b : J≤15) (v : Visita n i J)
    (e : ∀ j<i, ¬Visita n j J) (hi : 72<i) : 1000000*i<n%2^i := by
  obtain ⟨y,o,z,_,reg⟩ := hastaRetorno hn l
  obtain ⟨w,m,hw,g,pos,c,_,f,_⟩ := visitaVuelta y z reg
  have iw : i≤w := Nat.le_of_not_lt fun t =>
    e w t (subir u ⟨w,Nat.le_refl _,4,by have := g.1; omega,m,pos,by omega,f⟩)
  let r := n%2^i
  have pref := (residuo hn l).2.1
  have d : 6000000000000000000≤r := Nat.le_trans
    (Escala.base hn l (by omega) (fun o => e 72 hi (subir (by omega) o)))
    (Escala.masCifras (Nat.le_of_lt hi))
  have win (j : Nat) (p : 21≤j) (t : j+60<i) :=
    Quinto.ventana (by omega) reg g hw iw p t
  apply Classical.byContradiction
  intro neg
  change ¬1000000*i<r at neg
  let code := fun j => codigo60 (filaEn n (21+j)) (iterar (21+j) r)
  have cota : ∀ j<r/1000000-81, code j < 1923569466880*(10*r/31128880624384868352+1) := by
    intro j hj
    have t : 21+j+60<i := by omega
    have x := escalar hn (Una.cociente81 (i:=i) (j:=21+j) l a (by omega))
      (l.1 (21+j) (by omega)).2.1
    have alt : iterar (21+j) r≤10*r := by unfold r at *; omega
    have s := rango60 (win (21+j) (by omega) t)
    have aux : iterar (21+j) r/31128880624384868352≤10*r/31128880624384868352 := Nat.div_le_div_right alt
    unfold code codigo60
    change ancho 42 _+localiza 42 _ (iterar (21+j) r)<1923569466880 at s
    omega
  have iny : ∀ j k, j<k → k<r/1000000-81 → code j≠code k := by
    intro j k hj hk eq
    have x := lectura60 (win (21+j) (by omega) (by omega)) (win (21+k) (by omega) (by omega))
      (mismoResto pref (by omega) (by omega)) (mismoResto pref (by omega) (by omega)) eq
    exact sinChoque hn l a u b v e reg g hw iw (by omega : 21≤21+j)
      (by omega : 21+j<21+k) (by omega) x.1 x.2
  exact aritmetica d (palomar code cota iny)

theorem comun {n h i J : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (u : 4≤J) (b : J≤15) (v : Visita n i J)
    (e : ∀ j<i, ¬Visita n j J) : 25000*i<n%2^i := by
  by_cases hi : 72<i
  · have := millon hn l a u b v e hi; omega
  obtain ⟨j,p,k,s,m,_,c,d⟩ := v
  have ji : 21<j := Nat.lt_of_not_ge fun z => by
    have := primeras (residuo hn l).2.1 z k (by omega) m d; omega
  have := Escala.minimo (residuo hn l).2.1 (by omega : 21≤i)
  omega

#print axioms millon
#print axioms comun
end Franjas.VentanaLarga
