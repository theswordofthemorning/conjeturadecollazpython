/- Cota para el resto del prefijo en la primera marca (0,2,59).
   La inyección se hace antes de la marca. No supone terminación. -/
import UnaVentana
namespace Franjas.Una
open Salidas Reinicios AlturaVecinas
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def posicion81 (x y p q : Nat) : Clave :=
  if q=p+1 then (0,y-3*x,x%81) else (1+(p-q),3^(p-q)*y-x,x%81)

def filaEn81 (n j : Nat) :=
  posicion81 (iterar j n) (iterar j (n+1)) (peso j n) (peso j (n+1))

theorem leerFigura81 {x y p q z c : Nat} (f : Figura z c x y p q) :
    posicion81 x y p q = (z,c,x%81) := by
  unfold posicion81 Figura at *
  split at f
  · rw [if_pos f.1]
    congr 1
    · omega
    · rw [f.2,Nat.add_sub_cancel_left]
  · rw [if_neg (by omega), show p-q=z-1 by omega,f.2,Nat.add_sub_cancel_left]
    rw [show 1+(z-1)=z by omega]

theorem marcaFinal81 {n i : Nat} (g : Punto81 n i) : filaEn81 n i = (0,2,59) := by
  obtain ⟨q,y,x⟩ := g.2.1
  unfold filaEn81 posicion81
  rw [if_pos q,y,Nat.add_sub_cancel_left,x]

theorem antesMarca81 {n i j : Nat} (g : Punto81 n i) (a : 21≤j) (b : j<i) :
    Existe81 (filaEn81 n j) ∧ filaEn81 n j ≠ (0,2,59) := by
  obtain ⟨w,h,f,t,_⟩ := (g.2.2.2 j a b).1
  unfold filaEn81
  rw [leerFigura81 f,t]
  refine ⟨⟨w,h,rfl⟩,?_⟩
  have d := List.all_eq_true.mp cobertura81 w h
  simp only [admisible81,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at d
  intro e
  simp only [Prod.mk.injEq] at e
  omega

theorem pasar81 {n h i j : Nat} (hn : 500≤n) (l : Llega n n (n+1) 0 0 h)
    (g : Punto81 n i) (hi : i≤h) (a : 21≤j) (b : j<i) :
    prohibida81 (filaEn81 n j) (iterar j n%2) = false ∧
    filaEn81 n (j+1) = hija81 (filaEn81 n j) (iterar j n%2) := by
  obtain ⟨w,hw,f,t,d⟩ := (g.2.2.2 j a b).1
  have u := List.all_eq_true.mp cobertura81 w hw
  simp only [admisible81,Bool.and_eq_true,decide_eq_true_eq] at u
  have v := List.all_eq_true.mp sumas81 w hw
  simp only [sumaFila81,Bool.and_eq_true,beq_iff_eq] at v
  have m := l.1 (j+1) (by omega)
  rw [(ultimo j n).1,(ultimo j (n+1)).1] at m
  have f' := (forma u.1.1.1.1 u.1.1.1.2 f (marcha _) (marcha _) m).1
  have d' := cubre hn f' (marcha _) m d
  have e : filaEn81 n j = clave w := by unfold filaEn81; rw [leerFigura81 f,t]; rfl
  rw [e]
  constructor
  · unfold prohibida81
    dsimp only
    rw [v.1.1.1]
    dsimp only [clave]
    rw [dentroPaso f m,Bool.false_or]
    apply Bool.eq_false_iff.mpr
    intro z
    have r := desplazar81 l j (by omega)
    unfold En at r
    rw [show h-j=h-j.succ+1 by omega] at r
    exact imposible hn (sellar hn f' d' z) (avanza r)
  · unfold filaEn81
    rw [(ultimo j n).1,(ultimo j (n+1)).1,(ultimo j n).2,(ultimo j (n+1)).2,
        leerFigura81 f',mod81,t]
    rfl

theorem mismoResto81 {n i j : Nat} (e : n%2097152=1989627) (a : 21≤j) (b : j≤i) :
    iterar j (n%2^i)%81=(filaEn81 n j).2.2 := by
  have p := (levantarHasta (n:=n) (i:=21) (j:=21) (by omega)).2
  rw [show 2^21=2097152 by decide,e,show peso 21 1989627=14 by decide +kernel] at p
  have w := pesoCrece (n:=n) a
  obtain ⟨x,u⟩ := levantarHasta (n:=n) b
  rw [show peso j (n%2^i)=4+(peso j (n%2^i)-4) by omega, Nat.pow_add,Nat.mul_assoc] at x
  have z : iterar j (n%2^i)%81=iterar j n%81 := by omega
  unfold filaEn81 posicion81
  split <;> exact z

theorem cabe81 {n h i j k : Nat} (hn : 500≤n) (l : Llega n n (n+1) 0 0 h)
    (g : Punto81 n i) (hi : i≤h) (a : 21≤j) (b : j+k<i) :
    Admite81 k (filaEn81 n j) (iterar j (n%2^i)) := by
  induction k generalizing j with
  | zero => exact (antesMarca81 g a (by omega)).1
  | succ k ih =>
    obtain ⟨p,q⟩ := pasar81 hn l g hi a (by omega)
    rw [mismoBit (i:=i) (by omega : j<i)] at p q
    refine ⟨(antesMarca81 g a (by omega)).1,p,?_⟩
    rw [← q,← (ultimo j (n%2^i)).1]
    exact ih (by omega) (by omega)

theorem distintos81 {n h i j k : Nat} (hn : 500≤n) (l : Llega n n (n+1) 0 0 h)
    (g : Punto81 n i) (hi : i≤h) (a : 21≤j) (b : j<k) (c : k≤i)
    (f : filaEn81 n j = filaEn81 n k) (x : iterar j (n%2^i)=iterar k (n%2^i)) : False := by
  suffices t : ∀ d, ∀ u v, 21≤u → u<v → v+d=i → filaEn81 n u = filaEn81 n v →
      iterar u (n%2^i)=iterar v (n%2^i) → False from
    t (i-k) j k a b (by omega) f x
  intro d
  induction d with
  | zero =>
    intro u v hu hv he hh _
    rw [show v=i by omega,marcaFinal81 g] at hh
    exact (antesMarca81 g hu (by omega)).2 hh
  | succ d ih =>
    intro u v hu hv he hh hx
    apply ih (u+1) (v+1) (by omega) (by omega) (by omega)
    · rw [(pasar81 hn l g hi hu (by omega)).2,
          (pasar81 (j:=v) hn l g hi (by omega) (by omega)).2,
          mismoBit (i:=i) (by omega : u<i), mismoBit (i:=i) (by omega : v<i),hh,hx]
    · rw [(ultimo u _).1,(ultimo v _).1,hx]

theorem sinColision81 {n h i j k : Nat} (hn : 1<n) (l : Llega n n (n+1) 0 0 h)
    (g : Punto81 n i) (hi : i≤h) (a : 21≤j) (b : j<k) (c : k+16<i) :
    codigo81 (filaEn81 n j) (iterar j (n%2^i)) ≠ codigo81 (filaEn81 n k) (iterar k (n%2^i)) := by
  have e := (residuo (by omega) l).2.1
  have z : 500≤n := by omega
  intro h
  obtain ⟨eq,x⟩ := lectura81 (cabe81 z l g hi a (by omega)) (cabe81 (j:=k) z l g hi (by omega) c)
    (mismoResto81 e a (by omega)) (mismoResto81 e (by omega) (by omega)) h
  exact distintos81 z l g hi a b (by omega) eq x

theorem cociente81 {n h i j : Nat} (l : Llega n n (n+1) 0 0 h)
    (hi : i≤h) (a : j≤i) :
    3*n*iterar j (n%2^i) ≤ (3*(n%2^i)+j)*iterar j n := by
  induction j with
  | zero => simp [iterar,Nat.mul_comm,Nat.mul_left_comm]
  | succ j ih =>
    have ant := ih (by omega)
    have piso := (l.1 j (by omega)).1
    have eq := mismoBit (n:=n) (i:=i) (j:=j) (by omega)
    rw [(ultimo j _).1,(ultimo j _).1]
    have u := marcha (iterar j n)
    have v := marcha (iterar j (n%2^i))
    let b := 3*(n%2^i)+j
    change 3*n*iterar j (n%2^i) ≤ b*iterar j n at ant
    rw [show 3*(n%2^i)+j.succ=b+1 by unfold b; omega,Nat.add_mul,Nat.one_mul]
    rcases u with ⟨eu,u⟩|⟨eu,u⟩ <;> rcases v with ⟨ev,v⟩|⟨ev,v⟩
    · rw [u,v,Nat.mul_left_comm (3*n) 2,Nat.mul_left_comm b 2] at ant
      omega
    · omega
    · omega
    · have e1 := congrArg (fun y => b*y) u
      have e2 := congrArg (fun y => 3*n*y) v
      simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm b 3,Nat.mul_left_comm b 2,
        Nat.mul_left_comm (3*n) 3,Nat.mul_left_comm (3*n) 2] at e1 e2
      omega

theorem minimo81 {n h i : Nat} (hn : 1<n) (l : Llega n n (n+1) 0 0 h) (g : Punto81 n i) (_hi : i≤h) :
    1989627≤n%2^i := by
  have d := Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 (by have := g.1; omega : 21≤i))
  rw [show 2^21=2097152 by decide,(residuo (by omega) l).2.1] at d
  omega

theorem longitud81 {n h i : Nat} (hn : 1<n) (l : Llega n n (n+1) 0 0 h)
    (g : Punto81 n i) (hi : i≤h) : i < n%2^i := by
  let r := n%2^i
  have e : 1989627≤r := minimo81 hn l g hi
  apply Classical.byContradiction
  intro neg
  change ¬i<r at neg
  have v : 500≤n := by have := (residuo (by omega) l).2.1; omega
  let f := fun j => codigo81 (filaEn81 n (21+j)) (iterar (21+j) r)
  have u : ∀ j<r-37, f j < 342929*(12*r/5308416+1) := by
    intro j hj
    have w : 21+j+16<i := by omega
    have x := escalar (by omega : 0<n) (cociente81 (i:=i) (j:=21+j) l (by omega) (by omega))
      (l.1 (21+j) (by omega)).2.1
    have b : iterar (21+j) r ≤ 12*r := by unfold r; omega
    have d := rango81 (cabe81 v l g hi (by omega) w)
    unfold f codigo81
    unfold r at *
    omega
  have t := palomar f u (fun j k hj hk =>
    sinColision81 (j:=21+j) (k:=21+k) hn l g hi (by omega) (by omega) (by omega))
  omega

#print axioms longitud81
end Franjas.Una
