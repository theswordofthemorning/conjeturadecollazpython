/- Cuatro cifras ternarias bastan. A igual fecha, peso y banda de altura,
   tres cifras dejan dos decisiones distintas, incluso en H=107. -/
import AdelantoQuinto
namespace Franjas.Quinto
open Salidas Reinicios AlturaVecinas Capas
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def Aviso (n i : Nat) :=
  21<i ∧ iterar i n%81=20 ∧ 500*iterar i n≤1013*n

theorem cuatroCifras {n h k J : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : k≤h) (z : ¬Visita n k 4) (b : 5≤J) (c : J≤15) :
    Visita n k J ↔ ∃ i≤k, Aviso n i := by
  constructor
  · intro h
    obtain ⟨i,q,v,g,d⟩ := (equivalenciaQuinto hn l a z b c).1.mp h
    simp only [nuevo,Bool.or_eq_true,beq_iff_eq] at g
    exact ⟨i,q,v,by omega,d⟩
  rintro ⟨i,q,v,g,d⟩
  let s := iterar i n/81
  have t : iterar i n=81*s+20 := by unfold s; omega
  exact ⟨i,q,5,by omega,32*s+7,by omega,by omega,(Cinco.cinco s).trans t.symm⟩

namespace Ejemplos

def si := 102839577375057613550545968978939
def no := 119107362825679008354235307678715

def valida (n J : Nat) :=
  (∀ i : Fin 108, n≤iterar i.val n ∧ 2*iterar i.val n≤17*n ∧
    2*iterar i.val (n+1)≤17*n ∧ (i.val=107 ∨ iterar i.val n≠iterar i.val (n+1))) ∧
  iterar 107 n=iterar 107 (n+1) ∧ peso 107 n=peso 107 (n+1) ∧
  n%2097152=1989627 ∧ 0<n ∧
  (∀ i : Fin 5, seguro J 0 8 (iterar (22+i.val) n) (500*iterar (22+i.val) n/n) 2=true)

theorem leer {n J : Nat} (v : valida n J) :
    Llega n n (n+1) 0 0 107 ∧ (∀ i<107, iterar i n≠iterar i (n+1)) ∧ ¬Visita n 26 J := by
  obtain ⟨m,x,p,r,h,u⟩ := v
  refine ⟨⟨?_,x,by rw [p]⟩,?_,?_⟩
  · intro i b
    have y := m ⟨i,by omega⟩
    exact ⟨y.1,y.2.1,y.2.2.1⟩
  · intro i b
    exact (m ⟨i,by omega⟩).2.2.2.resolve_left (by simp; omega)
  rintro ⟨i,b,j,c,w,_,d,e⟩
  by_cases f : i≤21
  · have := primeras r f j (by omega) w e; omega
  have s := u ⟨i-22,by omega⟩
  dsimp only at s
  rw [show 22+(i-22)=i by omega] at s
  have y : Resto 8 (iterar i n) (iterar i n) := ⟨0,by simp⟩
  have g : Sin 0 n (iterar i n) := by intro k hk; omega
  have t := descarta s (by omega) g y (Nat.div_mul_le_self _ _) (by omega : j≤J)
    (by intro l _; omega) e
  omega

set_option maxHeartbeats 400000000 in
theorem muestras : valida si 4 ∧ valida no 5 := by
  unfold valida
  decide +kernel

theorem mismoDato :
    (∀ i : Fin 5, 500*iterar (22+i.val) si≤1013*si → iterar (22+i.val) si%27=20 →
      i.val=4) ∧
    peso 26 si=17 ∧ peso 26 no=17 ∧ iterar 26 si%81=20 ∧ iterar 26 no%81=74 ∧
    500*iterar 26 si/si=962 ∧ 500*iterar 26 no/no=962 ∧ Aviso si 26 ∧
    500*iterar 26 no≤1013*no := by
  unfold Aviso
  decide +kernel

theorem borde :
    Llega si si (si+1) 0 0 107 ∧ Llega no no (no+1) 0 0 107 ∧
    (∀ i<107, iterar i si≠iterar i (si+1)) ∧ (∀ i<107, iterar i no≠iterar i (no+1)) ∧
    (¬Visita si 26 4) ∧ Visita si 26 5 ∧ (¬Visita no 26 5) ∧
    (∀ d≤3, iterar 26 si%3^d=iterar 26 no%3^d) := by
  obtain ⟨a,b,c⟩ := leer muestras.1
  obtain ⟨d,e,f⟩ := leer muestras.2
  refine ⟨a,d,b,e,c,?_,f,?_⟩
  · apply (cuatroCifras (by decide : 0<si) a (by decide : 26≤107) c (by decide) (by decide)).mpr
    exact ⟨26,Nat.le_refl _,mismoDato.2.2.2.2.2.2.2.1⟩
  intro k hk
  have u := mismoDato.2.2.2.1
  have v := mismoDato.2.2.2.2.1
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with y|y|y|y <;> rw [y] <;> omega

#print axioms cuatroCifras
#print axioms muestras
#print axioms mismoDato
#print axioms borde

theorem mismoMarco :
    peso 26 (si+1)=17 ∧ peso 26 (no+1)=17 ∧
    iterar 26 (si+1)=iterar 26 si+6 ∧ iterar 26 (no+1)=iterar 26 no+6 ∧
    iterar 23 no%27=20 ∧ 500*iterar 23 no≤1013*no := by decide +kernel

theorem ningunaAnterior : (¬Visita si 25 5) ∧ (¬Visita no 25 5) := by
  obtain ⟨l,_,_,_,w,_,f,_⟩ := borde
  have v : ¬Visita si 25 4 := by
    rintro ⟨i,p,q⟩
    exact w ⟨i,by omega,q⟩
  constructor
  · intro h
    obtain ⟨i,p,t,g,r⟩ := (cuatroCifras (by decide : 0<si) l
      (by decide : 25≤107) v (by decide) (by decide)).mp h
    have z := mismoDato.1 ⟨i-22,by omega⟩
    dsimp only at z
    rw [show 22+(i-22)=i by omega] at z
    have := z r (by omega)
    omega
  rintro ⟨i,p,q⟩
  exact f ⟨i,by omega,q⟩

#print axioms mismoMarco
#print axioms ningunaAnterior
