/- Paso del árbol de prefijos al resto físico de un origen arbitrario. -/
import EscalaDatos
namespace Franjas.Escala
open Salidas Reinicios AlturaVecinas Capas
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem masCifras {n i j : Nat} (a : i≤j) : n%2^i ≤ n%2^j := by
  have e := Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 a)
  exact e ▸ Nat.mod_le (n%2^j) (2^i)

theorem minimo {n i : Nat} (r : n%2097152=1989627) (a : 21≤i) :
    1989627≤n%2^i := Nat.le_trans (Nat.le_of_eq r.symm) (masCifras a)

theorem levantar {n i : Nat} :
    iterar i n=iterar i (n%2^i)+3^peso i n*(n/2^i) ∧ peso i n=peso i (n%2^i) := by
  have g := levantarHasta (n:=n) (Nat.le_refl i)
  rw [g.2]
  refine ⟨?_,rfl⟩
  simpa only [Nat.sub_self,Nat.pow_zero,Nat.one_mul] using g.1

theorem razon {n i j : Nat} (a : j≤i) :
    (n%2^i)*iterar j n ≤ n*iterar j (n%2^i) := by
  let r := n%2^i
  let t := 2^(i-j)*(n/2^i)
  have e : n=r+2^j*t := by
    unfold r t
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le a,Nat.mod_add_div]
  have d := Nat.mul_le_mul_right t (pendiente r j)
  have f : iterar j n=iterar j r+3^peso j r*t := (levantarHasta a).1
  change r*iterar j n≤n*iterar j r
  rw [f,Nat.mul_add,e,Nat.add_mul]
  apply Nat.add_le_add_left
  rw [Nat.mul_left_comm,←Nat.mul_assoc,Nat.mul_right_comm (2^j) t]
  exact d

theorem suelo {n i j : Nat} (hn : 0<n) (a : j≤i) (h : n≤iterar j n) :
    n%2^i≤iterar j (n%2^i) := by
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [Nat.mul_comm n (n%2^i)]
  exact Nat.le_trans (Nat.mul_le_mul_left (n%2^i) h) (razon a)

theorem dentro {n x y p q i z c : Nat}
    (a : 0<n%2^i) (m : Marco n x y)
    (g : Figura z c x y p q) (b : x=iterar i n) :
    Dentro n x (banda z (n%2^i) (iterar i (n%2^i)) (3^peso i n) (2^i)) := by
  have t := altura m g
  unfold Dentro at t ⊢
  unfold banda
  dsimp only at t ⊢
  constructor
  · rcases Nat.le_total 500 (500*3^peso i n/2^i) with d|d
    · rw [Nat.max_eq_right d,b]
      apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos i)
      have u := Nat.mul_le_mul_right n (Nat.div_mul_le_self (500*3^peso i n) (2^i))
      rw [Nat.mul_right_comm _ (2^i),Nat.mul_assoc 500] at u
      rw [Nat.mul_assoc 500,Nat.mul_comm (iterar i n)]
      exact Nat.le_trans u (Nat.mul_le_mul_left 500 (pendiente n i))
    rw [Nat.max_eq_left d]; exact t.1
  · rcases Nat.le_total (if z=0 then 1417 else 4250)
        (500*iterar i (n%2^i)/(n%2^i)+1) with d|d
    · rw [Nat.min_eq_left d]; exact t.2
    rw [Nat.min_eq_right d,b]
    apply Nat.le_of_mul_le_mul_right _ a
    have u := Nat.mul_le_mul_right n
      (Nat.le_of_lt (Nat.lt_mul_div_succ (500*iterar i (n%2^i)) a))
    rw [Nat.mul_comm (n%2^i),Nat.mul_right_comm _ (n%2^i)] at u
    rw [Nat.mul_assoc 500,Nat.mul_comm (iterar i n)]
    have v := Nat.mul_le_mul_left 500 (razon (n:=n) (Nat.le_refl i))
    rw [Nat.mul_left_comm 500 n,Nat.mul_comm n] at v
    exact Nat.le_trans v u

theorem uno {n i : Nat} (_hn : 0<n) (r : n%2097152=1989627)
    (a : 21≤i) (b : i≤72) (no : ¬Visita n 72 1)
    (t : iterar i (n%2^i)%3=2) (u : 2*iterar i (n%2^i)≤3*(n%2^i)) : False := by
  have e := levantar (n:=n) (i:=i)
  have p : 14≤peso i n := by
    have f := (levantar (n:=n) (i:=21)).2
    rw [show 2^21=2097152 by decide,r,show peso 21 1989627=14 by decide] at f
    exact Nat.le_trans (Nat.le_of_eq f.symm) (pesoCrece a)
  have h := e.1
  rw [show peso i n=1+(peso i n-1) by omega,Nat.pow_add,Nat.pow_one,Nat.mul_assoc] at h
  have m : iterar i n%3=2 := by omega
  have d : 2*iterar i n≤3*n := by
    have z := minimo r a
    have v := Nat.mul_le_mul_left n u
    rw [Nat.mul_left_comm n 2,Nat.mul_left_comm n 3,Nat.mul_comm n (n%2^i)] at v
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<n%2^i)
    rw [Nat.mul_left_comm _ 2,Nat.mul_left_comm _ 3]
    have := razon (n:=n) (Nat.le_refl i)
    omega
  exact no ⟨i,b,1,by omega,(2*iterar i n-1)/3,by omega,by omega,
    by rw [iterar,iterar]; unfold T; split <;> omega⟩

def Prueba (n i k z c : Nat) :=
  arbol k z c (n%2^i) (iterar i (n%2^i)) (3^peso i n) (2^i) = true

theorem final {n i z c h : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (r : n%2097152=1989627) (a : 21≤i) (b : i≤72) (f : En n i (Figura z c))
    (hk : 72≤h) (no : ¬Visita n 72 1)
    (s : termina z c (n%2^i) (iterar i (n%2^i)) (3^peso i n) (2^i)) :
    6000000000000000000≤n%2^72 := by
  simp only [termina,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at s
  rcases s with ((u|u)|⟨u,v⟩)|u
  · exact Nat.le_trans u (masCifras b)
  · exact (Nat.not_lt_of_le (suelo hn (Nat.le_refl i) (l.1 i (by omega)).1) u).elim
  · exact (uno hn r a b no u v).elim
  have v := minimo r a
  have z := dentro (by omega : 0<n%2^i) (l.1 i (by omega)) f rfl
  exact (imposible (by omega : 500≤n) (sellar (by omega) f z u)
    (Una.desplazar81 l i (by omega))).elim

theorem leer {n i z c h k : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (r : n%2097152=1989627) (a : 21≤i) (b : i+k=72) (f : En n i (Figura z c))
    (hk : 72≤h) (no : ¬Visita n 72 1) (s : Prueba n i k z c) :
    6000000000000000000≤n%2^72 := by
  induction k generalizing i z c with
  | zero =>
    rw [Prueba,arbol] at s
    exact final hn l r a (by omega) f hk no s
  | succ k ih =>
    simp only [Prueba,arbol,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at s
    rcases s with g|⟨⟨hz,hc⟩,e⟩
    · exact final hn l r a (by omega) f hk no g
    let bit := n%2^(i+1)/2^i
    have t := Nat.mod_lt n (Nat.two_pow_pos (i+1))
    have v : bit<2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)).mpr (by rw [←Nat.pow_succ']; exact t)
    have m := Nat.mod_add_div (n%2^(i+1)) (2^i)
    rw [Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 (by omega : i≤i+1))] at m
    have mem (u : Nat) (lt : u<2) : u∈[0,1] := by simp; omega
    have e' := List.all_eq_true.mp e bit (mem bit v)
    have p := (levantar (n:=n) (i:=i)).2
    have x := (alzar i (n%2^i) bit).1
    rw [show n%2^i+2^i*bit=n%2^(i+1) from m,←p] at x
    rw [←x,←mismoBit (n:=n) (by omega : i<i+1)] at e'
    have ml : Marco n (T (iterar i n)) (T (iterar i (n+1))) := by
      have ml := l.1 (i+1) (by omega)
      rw [(ultimo i n).1,(ultimo i (n+1)).1] at ml
      exact ml
    refine ih (i:=i+1) (by omega) (by omega)
      (z:=indice z c (iterar i n%2)) (c:=distancia z c (iterar i n%2)) ?_ ?_
    · unfold En
      rw [(ultimo i n).1,(ultimo i (n+1)).1,(ultimo i n).2,(ultimo i (n+1)).2]
      exact (forma hz hc f (marcha _) (marcha _) ml).1
    unfold Prueba
    rw [(ultimo i (n%2^(i+1))).1,(ultimo i n).2,Nat.pow_succ',Nat.pow_add]
    rw [show n%2^i+2^i*bit=n%2^(i+1) from m,Nat.pow_succ'] at e'
    exact e'

theorem base {n h : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (hk : 72≤h) (no : ¬Visita n 72 1) :
    6000000000000000000≤n%2^72 := by
  have r := (residuo hn l).2.1
  have p := levantar (n:=n) (i:=21)
  have q := levantar (n:=n+1) (i:=21)
  rw [show 2^21=2097152 by decide,r,show peso 21 1989627=14 by decide] at p
  have d : (n+1)%2097152=1989628 := by omega
  rw [show 2^21=2097152 by decide,d,show peso 21 1989628=13 by decide] at q
  refine leer (z:=2) (c:=4) (i:=21) (k:=51) hn l r (by decide) (by decide) ?_ hk no ?_
  · unfold En
    simp only [Figura,Nat.reduceEqDiff,if_false]
    obtain ⟨u,v⟩ := p
    obtain ⟨w,z⟩ := q
    rw [v,show iterar 21 1989627=4537745 by decide] at u
    rw [z,show iterar 21 1989628=1512583 by decide] at w
    omega
  unfold Prueba
  rw [show 2^21=2097152 by decide,r,p.2,show iterar 21 1989627=4537745 by decide]
  exact ramas

#print axioms base
end Franjas.Escala
