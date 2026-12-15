/- Del visitante físico a un certificado en todos los levantamientos
   de la clase binaria leída hasta su sitio. -/
import CostoEscala
import PlazosFusion
namespace Franjas.Escala
open Salidas Reinicios AlturaVecinas Capas Plazos
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem separar {G p a i j : Nat} (s : Separa G (p-a) (i-j)) (v : j≤i) :
    (G+1)*2^i≤G*(2^j*3^(p-a)) ∨ (G+1)*(2^j*3^(p-a))≤G*2^i := by
  have e : 2^i=2^j*2^(i-j) := by rw [←Nat.pow_add,Nat.add_sub_of_le v]
  rw [e,Nat.mul_left_comm (G+1) (2^j),Nat.mul_left_comm G (2^j),
    Nat.mul_left_comm (G+1) (2^j),Nat.mul_left_comm G (2^j)]
  exact Or.imp (Nat.mul_le_mul_left _) (Nat.mul_le_mul_left _) s

theorem inversaConOrigen {j u X a L t : Nat} (hj : j≤5) (g : 1989627≤X)
    (v : peso j u=a) (f : iterar j u=X+3^a*L*t) :
    ∃ m, 0<m ∧ peso j m=a ∧ iterar j m=X ∧ u=m+2^j*L*t ∧ ∀ k, iterar j (m+2^j*L*k)=X+3^a*L*k := by
  let w := u%2^j
  let y := u/2^j
  have d : w+2^j*y=u := Nat.mod_add_div u (2^j)
  have p := alzar j w y
  rw [d,f,v] at p
  have z : peso j w=a := p.2.symm
  have c : iterar j w<X := by
    have vw : w<2^j := Nat.mod_lt _ (Nat.two_pow_pos j)
    have u1 := visitante j w
    have ya := Nat.pow_le_pow_right (by decide : 0<3) (Nat.le_trans (pesoMax j w) hj)
    have u2 := Nat.mul_le_mul_right (w+2^j) ya
    have b := Nat.pow_le_pow_right (by decide : 0<2) hj
    have y1 := Nat.mul_le_mul_right (iterar j w) (Nat.two_pow_pos j)
    omega
  have h : L*t≤y := by
    rw [z,Nat.mul_assoc] at p
    apply Nat.le_of_not_lt
    intro e
    have := Nat.mul_le_mul_left (3^a) (Nat.le_of_lt e)
    omega
  let m := w+2^j*(y-L*t)
  have b := (alzar j w (y-L*t))
  rw [z,Nat.mul_sub (3^a),←Nat.mul_assoc (3^a)] at b
  have eq : iterar j m=X := by
    rw [z] at p
    unfold m
    omega
  have hpos : 0<m := by
    by_cases m0 : m=0
    · rw [m0,nula] at eq; omega
    omega
  have origen : u=m+2^j*L*t := by
    unfold m
    rw [Nat.mul_sub,←Nat.mul_assoc]
    have := Nat.mul_le_mul_left (2^j) h
    rw [←Nat.mul_assoc] at this
    omega
  refine ⟨m,hpos,b.2,eq,origen,?_⟩
  intro k
  rw [Nat.mul_assoc (2^j),(alzar j m (L*k)).1,eq,show peso j m=a from b.2,Nat.mul_assoc]

theorem inversa {j u X a L t : Nat} (hj : j≤5) (g : 1989627≤X)
    (v : peso j u=a) (f : iterar j u=X+3^a*L*t) :
    ∃ m, 0<m ∧ peso j m=a ∧ iterar j m=X ∧ ∀ k, iterar j (m+2^j*L*k)=X+3^a*L*k := by
  obtain ⟨m,hm,pm,e,_,v⟩ := inversaConOrigen hj g v f
  exact ⟨m,hm,pm,e,v⟩

theorem sitio {n i j u h G : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : 21≤i) (b : i≤h) (c : j≤5) (d : u<n) (e : iterar j u=iterar i n)
    (se : Separa G (peso i n-peso j u) (i-j))
    (g : (G+1)*i<3*(n%2^i)) (f : G*32<n) : Certificado n i j := by
  have r := (residuo hn l).2.1
  have t := minimo r a
  have s : ∀ k≤i, n%2^i≤iterar k (n%2^i) :=
    fun k hk => suelo hn hk (l.1 k (by omega)).1
  have x := s i (Nat.le_refl i)
  have p := (levantar (n:=n) (i:=21)).2
  rw [show 2^21=2097152 by decide,r,show peso 21 1989627=14 by decide] at p
  have pa : peso j u≤peso i n := by
    have := pesoCrece (n:=n) a
    have := pesoMax j u
    omega
  let L := 3^(peso i n-peso j u)
  have aj : 3^peso j u*L=3^peso i n := by
    unfold L; rw [←Nat.pow_add,Nat.add_sub_of_le pa]
  have fac : 3^peso j u*(2^j*L)=2^j*3^peso i n := by
    rw [Nat.mul_left_comm,aj]
  have vz := visitante j u
  rw [e] at vz
  have bas := levantar (n:=n) (i:=i)
  obtain ⟨m,m0,pm,hm,lev⟩ := inversa (u:=u) (L:=L) (t:=n/2^i) c (Nat.le_trans t x)
    rfl (by rw [aj,e]; exact bas.1)
  have hi := pendiente m j
  rw [hm,pm] at hi
  rcases separar se (by omega) with y|y
  · have z := costoso fac (Nat.pow_pos (by decide)) (pendiente n i) vz
    exact (grandeImposible y z (Nat.two_pow_pos i) d
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left G
        (Nat.pow_le_pow_right (by decide : 0<2) c)) f)).elim
  have v := costo s
  rw [←bas.2] at v
  obtain ⟨mm,bb⟩ := margen y (barato fac (Nat.pow_pos (by decide)) v hi)
    (Nat.two_pow_pos _) g
  refine ⟨j,m,2^j*L,Nat.le_refl _,by omega,m0,mm,
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide)),Nat.le_of_lt bb,?_⟩
  intro w
  rw [lev,aj,(alzar i (n%2^i) w).1,bas.2]

def Afin (n k J : Nat) := ∃ i≤k, Certificado n i J

theorem ampliar {n i j k J : Nat} (a : i≤k) (b : j≤J) (c : Certificado n i j) :
    Afin n k J := by
  obtain ⟨l,m,s,v,f⟩ := c
  exact ⟨i,a,l,m,s,Nat.le_trans v b,f⟩

theorem convertir {n h k J : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (hk : k≤h) (b : k≤1617916032) (v : Visita n k J) (s : J≤5) :
    Afin n k J := by
  have r := (residuo hn l).2.1
  have temprano (i j u : Nat) (ai : i≤k) (p : i≤72) (q : j≤min i J)
      (hu : u<n) (e : iterar j u=iterar i n) : Afin n k J := by
    by_cases a : i≤21
    · have := primeras r a j (by omega) u e
      omega
    have t := minimo r (by omega : 21≤i)
    exact ampliar ai (by omega : j≤J)
      (sitio hn l (by omega) (by omega) (by omega) hu e
        (intervaloCorto (by omega) (by omega)) (by omega) (by omega))
  obtain ⟨i,ai,j,q,u,_,hu,e⟩ := v
  by_cases p : i≤72
  · exact temprano i j u ai p q hu e
  have hx : 1≤J := by
    by_cases j0 : j=0
    · rw [j0,iterar] at e
      have := (l.1 i (by omega)).1
      omega
    omega
  by_cases w : Visita n 72 1
  · obtain ⟨o,ao,t,bt,y,_,hy,ey⟩ := w
    exact temprano o t y (by omega) ao (by omega) hy ey
  have t := Nat.le_trans (base hn l (by omega) w) (masCifras (n:=n) (by omega : 72≤i))
  have nr := Nat.mod_le n (2^i)
  exact ampliar ai (by omega : j≤J)
    (sitio hn l (by omega) (by omega) (by omega) hu e
      (intervaloLargo (by omega) (by omega)) (by omega) (by omega))

theorem equivalencia {n h k J : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (hk : k≤h) (b : k≤1617916032) (j : J≤15) :
    Afin n k J ↔ Visita n k J := by
  constructor
  · rintro ⟨i,a,c⟩
    obtain ⟨v,u,hj,hi,m,e⟩ := fisica c
    have pos : 0<u := by
      by_cases t : u=0
      · rw [t,nula] at e
        have := (l.1 i (by omega)).1
        omega
      omega
    exact ⟨i,a,v,by omega,u,pos,m,e⟩
  intro v
  by_cases j5 : J≤5
  · exact convertir hn l hk b v j5
  have w : Visita n k 15 := by
    obtain ⟨i,a,t,q,u,f⟩ := v
    exact ⟨i,a,t,by omega,u,f⟩
  have y := convertir hn l hk b ((primerasVisitas hn l hk).2.mpr w) (Nat.le_refl _)
  obtain ⟨i,a,c⟩ := y
  exact ampliar a (by omega) c

theorem presupuestos {n h k : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (hk : k≤h) (b : k≤1617916032) :
    (Afin n k 1 ↔ Afin n k 3) ∧ (Afin n k 5 ↔ Afin n k 15) := by
  rw [equivalencia hn l hk b (by decide : 1≤15),
      equivalencia hn l hk b (by decide : 3≤15),
      equivalencia hn l hk b (by decide : 5≤15),
      equivalencia hn l hk b (by decide : 15≤15)]
  exact primerasVisitas hn l hk

#print axioms sitio
#print axioms equivalencia
#print axioms presupuestos
end Franjas.Escala
