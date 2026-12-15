/- Gatas y Ratón. Una visita corta da la misma rama inversa en
   todos los levantamientos. La visitante es menor a partir de un corte. -/
import TransferenciaEscala
namespace Franjas.Escala
open Salidas Reinicios AlturaVecinas Capas Plazos
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem costoIzquierdo {n i : Nat} (r : n%2097152=1989627) (a : 21≤i) :
    3^peso i n*(n+1) ≤ 2^i*iterar i n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  clear a
  induction k with
  | zero =>
    have b := levantar (n:=n) (i:=21)
    have e := Nat.mod_add_div n (2^21)
    rw [show 2^21=2097152 by decide,r,show peso 21 1989627=14 by decide,
      show iterar 21 1989627=4537745 by decide] at b
    rw [show 2^21=2097152 by decide,r] at e
    rw [b.1,b.2]
    omega
  | succ k ih =>
    let i := 21+k
    change 3^peso (i+1) n*(n+1) ≤ 2^(i+1)*iterar (i+1) n
    rw [(ultimo i n).1,(ultimo i n).2,Nat.pow_add,Nat.pow_succ,Nat.mul_right_comm,
      Nat.mul_assoc (2^i)]
    rcases marcha (iterar i n) with ⟨e,v⟩|⟨e,v⟩
    · rw [e,Nat.pow_zero,Nat.mul_one,←v]
      exact ih
    · rw [e,Nat.pow_one,←v,Nat.mul_add (2^i),←Nat.mul_assoc (2^i),Nat.mul_right_comm (2^i)]
      exact Nat.le_trans (Nat.mul_le_mul_right 3 ih) (Nat.le_add_right _ _)

theorem residuosCortos : ∀ j : Fin 6, ∀ w : Fin 32,
    2^j.val ≤ 3^peso j.val w.val →
    2^j.val * iterar j.val w.val < 3^peso j.val w.val*(w.val+2) := by decide +kernel

theorem costoCorto {j n u : Nat} (a : j≤5) (b : 1989627≤n) (c : u<n)
    (d : n≤iterar j u) : 2^j*iterar j u < 3^peso j u*(n+1) := by
  have w : 2^j≤32 := Nat.pow_le_pow_right (by decide : 0<2) a
  have g : 2^j≤3^peso j u := by
    apply Nat.le_of_not_lt
    intro h
    have hn := Nat.mul_le_mul_right n (show 3^peso j u+1≤2^j by omega)
    rw [Nat.add_mul,Nat.one_mul] at hn
    have h1 := Nat.mul_le_mul_left (2^j) d
    have h2 := Nat.le_trans (visitante j u)
      (Nat.mul_le_mul_left (3^peso j u) (show u+2^j≤n+32 by omega))
    rw [Nat.mul_add] at h2
    omega
  have lut := levantar (n:=u) (i:=j)
  rw [lut.2] at g
  have e := residuosCortos ⟨j,by omega⟩ ⟨u%2^j,
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos j)) w⟩ g
  dsimp only at e
  rw [lut.1,lut.2,Nat.mul_add,Nat.mul_left_comm (2^j) (3^peso j (u%2^j))]
  apply Nat.lt_of_lt_of_le (Nat.add_lt_add_right e _)
  rw [←Nat.mul_add]
  apply Nat.mul_le_mul_left
  have := Nat.mod_add_div u (2^j)
  omega

#print axioms residuosCortos
#print axioms costoCorto

theorem estricta {A B D W b n x : Nat} (e : D*b=W*A)
    (q : A*(n+1)≤B*x) (p : W*x<D*(n+1)) (f : 0<B) : b<B := by
  apply Nat.lt_of_mul_lt_mul_right (a:=n+1)
  apply Nat.lt_of_mul_lt_mul_left (a:=D)
  rw [←Nat.mul_assoc,e,Nat.mul_assoc,Nat.mul_left_comm D]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ q)
  rw [Nat.mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left p f

theorem proporcion {A D b W t m u x X : Nat} (e : D*b=W*A) (h : 0<D)
    (f : D*m≤W*X) (g : u=m+b*t) (l : x=X+A*t) : x*m≤X*u := by
  have r : A*m≤X*b := by
    apply Nat.le_of_mul_le_mul_left _ h
    rw [Nat.mul_left_comm D A,Nat.mul_left_comm D X,e]
    apply Nat.le_trans (Nat.mul_le_mul_left _ f)
    exact Nat.le_of_eq (by ac_rfl)
  rw [g,l,Nat.add_mul,Nat.mul_add]
  exact Nat.add_le_add_left (by rw [Nat.mul_right_comm,←Nat.mul_assoc X]; exact Nat.mul_le_mul_right t r) _

theorem recargo {n r i X x m u : Nat} (hx : 0<x)
    (a : 3*n*X≤(3*r+i)*x) (b : x*m≤X*u) (c : u<n) (d : 0<r) :
    3*m<3*r+i := by
  have g : 3*n*(x*m)<(3*r+i)*x*n := by
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ b)
    rw [←Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ a)
      (Nat.mul_lt_mul_of_pos_left c (Nat.mul_pos (by omega) hx))
  have e : 3*m*x*n<(3*r+i)*x*n := by
    rw [show 3*m*x*n=3*n*(x*m) by ac_rfl]
    exact g
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right e)

theorem tresModOcho (k : Nat) : 3^k%8=1 ∨ 3^k%8=3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

theorem margenPar {i j k : Nat} (c : j+3≤i) (v : 2^j*3^k<2^i) :
    2^j*3^k+5*2^j≤2^i := by
  rw [show 2^i=2^j*2^(i-j) by rw [←Nat.pow_add,Nat.add_sub_of_le (by omega : j≤i)]] at v ⊢
  rw [Nat.mul_comm 5,←Nat.mul_add]
  apply Nat.mul_le_mul_left
  have y := Nat.lt_of_mul_lt_mul_left v
  have d : 2^(i-j)%8=0 := by
    rw [show i-j=3+(i-j-3) by omega,Nat.pow_add]
    exact Nat.mul_mod_right 8 _
  have := tresModOcho k
  omega

def Rama (n i j u m b : Nat) :=
  0<j ∧ 0<m ∧ 0<b ∧ b+5*2^j≤2^i ∧ 3*m<3*(n%2^i)+i ∧ u=m+b*(n/2^i) ∧
  ∀ t, iterar j (m+b*t)=iterar i (n%2^i+2^i*t)

theorem ramaCorta {n h i j u : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (c : j≤min i 5) (d : u<n) (e : iterar j u=iterar i n) :
    ∃ m b, Rama n i j u m b := by
  have r := (residuo hn l).2.1
  have ini : 21<i := by
    apply Nat.lt_of_not_ge
    intro z
    have := primeras r z j (by omega) u e
    omega
  have t := minimo r (Nat.le_of_lt ini)
  have paso := (l.1 i a).1
  have s := suelo hn (Nat.le_refl i) paso
  have p := (levantar (n:=n) (i:=21)).2
  rw [show 2^21=2097152 by decide,r,show peso 21 1989627=14 by decide] at p
  have pa : peso j u≤peso i n := by
    have := pesoCrece (n:=n) (Nat.le_of_lt ini)
    have := pesoMax j u
    omega
  let L := 3^(peso i n-peso j u)
  have aj : 3^peso j u*L=3^peso i n := by
    unfold L; rw [←Nat.pow_add,Nat.add_sub_of_le pa]
  have fac : 3^peso j u*(2^j*L)=2^j*3^peso i n := by
    rw [Nat.mul_left_comm,aj]
  have bas := levantar (n:=n) (i:=i)
  obtain ⟨m,m0,pm,hm,origen,lev⟩ := inversaConOrigen (u:=u) (L:=L) (t:=n/2^i)
    (by omega : j≤5) (Nat.le_trans t s) rfl (by rw [aj,e]; exact bas.1)
  have hi := pendiente m j
  rw [hm,pm] at hi
  have p1 := proporcion fac (Nat.pow_pos (by decide)) hi origen bas.1
  have p2 := recargo (Nat.lt_of_lt_of_le hn paso) (Una.cociente81 l a (Nat.le_refl _))
    p1 d (by omega)
  have g := costoCorto (by omega : j≤5) (Nat.le_trans t (Nat.mod_le _ _)) d (e.symm ▸ paso)
  rw [e] at g
  have v := estricta fac (costoIzquierdo r (Nat.le_of_lt ini)) g (Nat.two_pow_pos _)
  have j0 : 0<j := by
    by_cases z : j=0
    · rw [z,iterar] at e; omega
    omega
  refine ⟨m,2^j*L,j0,m0,Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide)),
    margenPar (by omega) v,p2,origen,?_⟩
  intro w
  rw [lev,aj,(alzar i (n%2^i) w).1,bas.2]

#print axioms ramaCorta

def umbral (r m B b : Nat) :=
  if m<r then 0 else (m-r)/(B-b)+1

theorem exacto {r m B b t : Nat} (a : b<B) :
    umbral r m B b≤t ↔ m+b*t<r+B*t := by
  unfold umbral
  have e := Nat.mul_le_mul_right t (Nat.le_of_lt a)
  by_cases h : m<r
  · rw [if_pos h]; omega
  rw [if_neg h,Nat.add_one_le_iff,Nat.div_lt_iff_lt_mul (by omega : 0<B-b),
    Nat.mul_comm t,Nat.sub_mul]
  omega

theorem inicioClaro {n i j u m b : Nat} (r : Rama n i j u m b) :
    umbral (n%2^i) m (2^i) b ≤ (i+29)/30 ∧
    umbral (n%2^i) m (2^i) b ≤ n/2^i ↔ u<n := by
  obtain ⟨j0,_,_,p,q,v,_⟩ := r
  have f := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤j from j0)
  have z : b+10≤2^i := by omega
  rw [exacto (by omega : b<2^i),exacto (by omega : b<2^i)]
  have d := Nat.mul_le_mul_right ((i+29)/30) z
  rw [Nat.add_mul] at d
  have := Nat.mod_add_div n (2^i)
  omega

theorem levantamientos {n h k J : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (hk : k≤h) (q : J≤15) :
    Visita n k J ↔ ∃ i≤k, ∃ j≤min i (min J 5), ∃ u m b,
      Rama n i j u m b ∧ umbral (n%2^i) m (2^i) b ≤ (i+29)/30 ∧
      umbral (n%2^i) m (2^i) b ≤ n/2^i := by
  constructor
  · intro v
    have c : Visita n k (min J 5) := by
      by_cases a : J≤5
      · rw [Nat.min_eq_left a]; exact v
      rw [Nat.min_eq_right (by omega : 5≤J)]
      apply (primerasVisitas hn l hk).2.mpr
      obtain ⟨i,ai,j,aj,u,w⟩ := v
      exact ⟨i,ai,j,by omega,u,w⟩
    obtain ⟨i,ai,j,aj,u,_,d,e⟩ := c
    obtain ⟨m,b,r⟩ := ramaCorta hn l (Nat.le_trans ai hk) (by omega : j≤min i 5) d e
    exact ⟨i,ai,j,aj,u,m,b,r,(inicioClaro r).mpr d⟩
  rintro ⟨i,ai,j,aj,u,m,b,r,c⟩
  have d := (inicioClaro r).mp c
  obtain ⟨_,a,_,_,_,e,f⟩ := r
  refine ⟨i,ai,j,by omega,u,by omega,d,?_⟩
  have y := f (n/2^i)
  rw [Nat.mod_add_div,←e] at y
  exact y

#print axioms exacto
#print axioms inicioClaro
#print axioms levantamientos
