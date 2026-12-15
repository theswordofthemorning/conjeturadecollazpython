/- Transferencia al resto mínimo de longitud i. Se cuenta antes de la marca,
   sin suponer que el representante mínimo conserve el suelo o el techo. -/
import VentanasVisita
namespace Franjas
open Salidas Reinicios AlturaVecinas
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def posicion (x y p q : Nat) : Clave :=
  if q=p+1 then (0,y-3*x,x%27) else (1+(p-q),3^(p-q)*y-x,x%27)

def filaEn (n j : Nat) :=
  posicion (iterar j n) (iterar j (n+1)) (peso j n) (peso j (n+1))

theorem leerFigura {x y p q z c : Nat} (f : Figura z c x y p q) :
    posicion x y p q = (z,c,x%27) := by
  unfold posicion Figura at *
  split at f
  · rw [if_pos f.1]
    congr 1
    · omega
    · rw [f.2,Nat.add_sub_cancel_left]
  · rw [if_neg (by omega), show p-q=z-1 by omega,f.2,Nat.add_sub_cancel_left]
    rw [show 1+(z-1)=z by omega]

theorem marcaFinal {n i : Nat} (g : Punto n i) : filaEn n i = (0,11,20) := by
  obtain ⟨q,y,x⟩ := g.2.1
  unfold filaEn posicion
  rw [if_pos q,y,Nat.add_sub_cancel_left,x]

theorem antesMarca {n i j : Nat} (g : Punto n i) (a : 21≤j) (b : j<i) :
    Existe (filaEn n j) ∧ filaEn n j ≠ (0,11,20) := by
  obtain ⟨w,h,f,t,_⟩ := (g.2.2.2 j a b).1
  unfold filaEn
  rw [leerFigura f,t]
  refine ⟨⟨w,h,rfl⟩,?_⟩
  have d := List.all_eq_true.mp cobertura w h
  simp only [admisible,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at d
  intro e
  simp only [Prod.mk.injEq] at e
  omega

theorem pasar {n h i j : Nat} (hn : 500≤n) (l : Regresa n n (n+1) 0 0 h)
    (g : Punto n i) (hi : i<h) (a : 21≤j) (b : j<i) :
    prohibida (filaEn n j) (iterar j n%2) = false ∧
    filaEn n (j+1) = hija (filaEn n j) (iterar j n%2) := by
  obtain ⟨w,hw,f,t,d⟩ := (g.2.2.2 j a b).1
  have u := List.all_eq_true.mp cobertura w hw
  simp only [admisible,Bool.and_eq_true,decide_eq_true_eq] at u
  have v := List.all_eq_true.mp sumas w hw
  simp only [sumaFila,Bool.and_eq_true,beq_iff_eq] at v
  have m := l.1 (j+1) (by omega)
  rw [(ultimo j n).1,(ultimo j (n+1)).1] at m
  have f' := (forma u.1.1.1.1.1 u.1.1.1.1.2 f (marcha _) (marcha _) m).1
  have d' := cubre hn f' (marcha _) m d
  have e : filaEn n j = clave w := by unfold filaEn; rw [leerFigura f,t]; rfl
  rw [e]
  constructor
  · unfold prohibida
    dsimp only
    rw [v.1.1.1]
    apply Bool.eq_false_iff.mpr
    intro z
    have r := desplazar l j (by omega)
    unfold En at r
    rw [show h-j=h-j.succ+1 by omega] at r
    exact sinVuelta hn (sellar hn f' d' z) (andar r)
  · unfold filaEn
    rw [(ultimo j n).1,(ultimo j (n+1)).1,(ultimo j n).2,(ultimo j (n+1)).2,
        leerFigura f',mod27,t]
    rfl

theorem levantarHasta {n i j : Nat} (h : j≤i) :
    let r := n%2^i
    iterar j n=iterar j r+3^peso j r*(2^(i-j)*(n/2^i)) ∧ peso j n=peso j r := by
  have e := alzar j (n%2^i) (2^(i-j)*(n/2^i))
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le h,Nat.mod_add_div] at e
  exact e

theorem mismoBit {n i j : Nat} (h : j<i) :
    iterar j n%2=iterar j (n%2^i)%2 := by
  have e := (levantarHasta (n:=n) (Nat.le_of_lt h)).1
  rw [show i-j=(i-j-1)+1 by omega,Nat.pow_succ',Nat.mul_assoc,
      Nat.mul_left_comm (3^_) 2] at e
  omega

theorem pesoCrece {n i j : Nat} (a : i≤j) : peso i n ≤ peso j n := by
  induction j with
  | zero => rw [show i=0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e]; exact Nat.le_refl _
    have := ih (by omega)
    rw [(ultimo j n).2]
    omega

theorem mismoResto {n i j : Nat} (e : n%2097152=1989627) (a : 21≤j) (b : j≤i) :
    iterar j (n%2^i)%27=(filaEn n j).2.2 := by
  have p := (levantarHasta (n:=n) (i:=21) (j:=21) (by omega)).2
  rw [show 2^21=2097152 by decide,e,show peso 21 1989627=14 by decide +kernel] at p
  have w := pesoCrece (n:=n) a
  obtain ⟨x,u⟩ := levantarHasta (n:=n) b
  rw [show peso j (n%2^i)=3+(peso j (n%2^i)-3) by omega, Nat.pow_add,Nat.mul_assoc] at x
  have z : iterar j (n%2^i)%27=iterar j n%27 := by omega
  unfold filaEn posicion
  split <;> exact z

theorem cabe {n h i j k : Nat} (hn : 500≤n) (l : Regresa n n (n+1) 0 0 h)
    (g : Punto n i) (hi : i<h) (a : 21≤j) (b : j+k<i) :
    Admite k (filaEn n j) (iterar j (n%2^i)) := by
  induction k generalizing j with
  | zero => exact (antesMarca g a (by omega)).1
  | succ k ih =>
    obtain ⟨p,q⟩ := pasar hn l g hi a (by omega)
    rw [mismoBit (i:=i) (by omega : j<i)] at p q
    refine ⟨(antesMarca g a (by omega)).1,p,?_⟩
    rw [← q,← (ultimo j (n%2^i)).1]
    exact ih (by omega) (by omega)

theorem distintos {n h i j k : Nat} (hn : 500≤n) (l : Regresa n n (n+1) 0 0 h)
    (g : Punto n i) (hi : i<h) (a : 21≤j) (b : j<k) (c : k≤i)
    (f : filaEn n j = filaEn n k) (x : iterar j (n%2^i)=iterar k (n%2^i)) : False := by
  suffices t : ∀ d, ∀ u v, 21≤u → u<v → v+d=i → filaEn n u = filaEn n v →
      iterar u (n%2^i)=iterar v (n%2^i) → False from
    t (i-k) j k a b (by omega) f x
  intro d
  induction d with
  | zero =>
    intro u v hu hv he hh _
    rw [show v=i by omega,marcaFinal g] at hh
    exact (antesMarca g hu (by omega)).2 hh
  | succ d ih =>
    intro u v hu hv he hh hx
    apply ih (u+1) (v+1) (by omega) (by omega) (by omega)
    · rw [(pasar hn l g hi hu (by omega)).2,
          (pasar (j:=v) hn l g hi (by omega) (by omega)).2,
          mismoBit (i:=i) (by omega : u<i), mismoBit (i:=i) (by omega : v<i),hh,hx]
    · rw [(ultimo u _).1,(ultimo v _).1,hx]

theorem sinColision {n h i j k : Nat} (hn : 1<n) (l : Regresa n n (n+1) 0 0 h)
    (g : Punto n i) (hi : i<h) (a : 21≤j) (b : j<k) (c : k+18<i) :
    codigo (filaEn n j) (iterar j (n%2^i)) ≠ codigo (filaEn n k) (iterar k (n%2^i)) := by
  have e := (residuoVuelta hn (by omega) l).2.1
  have z : 500≤n := by omega
  intro h
  obtain ⟨eq,x⟩ := lectura (cabe z l g hi a (by omega)) (cabe (j:=k) z l g hi (by omega) c)
    (mismoResto e a (by omega)) (mismoResto e (by omega) (by omega)) h
  exact distintos z l g hi a b (by omega) eq x

theorem cociente {n h i j : Nat} (l : Regresa n n (n+1) 0 0 h)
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

theorem escalar {n x y a c d : Nat} (hn : 0<n)
    (p : 3*n*y ≤ a*x) (q : c*x ≤ d*n) : 3*c*y ≤ a*d := by
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    3*c*y*n = c*(3*n*y) := by ac_rfl
    _ ≤ c*(a*x) := Nat.mul_le_mul_left c p
    _ = a*(c*x) := by ac_rfl
    _ ≤ a*(d*n) := Nat.mul_le_mul_left a q
    _ = a*d*n := by ac_rfl

theorem minimo {n h i : Nat} (hn : 1<n) (l : Regresa n n (n+1) 0 0 h) (g : Punto n i) (hi : i<h) :
    1989627≤n%2^i := by
  have d := Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 (by have := g.1; omega : 21≤i))
  rw [show 2^21=2097152 by decide,(residuoVuelta hn (by omega) l).2.1] at d
  omega

theorem longitud {n h i : Nat} (hn : 1<n) (l : Regresa n n (n+1) 0 0 h)
    (g : Punto n i) (hi : i<h) : 5*i < n%2^i := by
  let r := n%2^i
  have e : 1989627≤r := minimo hn l g hi
  apply Classical.byContradiction
  intro neg
  change ¬5*i<r at neg
  have v : 500≤n := by have := (residuoVuelta hn (by omega) l).2.1; omega
  let f := fun j => codigo (filaEn n (21+j)) (iterar (21+j) r)
  have u : ∀ j<r/5-39, f j < 77317*(10*r/7077888+1) := by
    intro j hj
    have w : 21+j+18<i := by omega
    have x := escalar (by omega : 0<n) (cociente (i:=i) (j:=21+j) l (by omega) (by omega))
      (l.1 (21+j) (by omega)).2.1
    have b : iterar (21+j) r ≤ 10*r := by unfold r; omega
    have d := rango (cabe v l g hi (by omega) w)
    unfold f codigo
    unfold r at *
    omega
  have t := palomar f u (fun j k hj hk =>
    sinColision (j:=21+j) (k:=21+k) hn l g hi (by omega) (by omega) (by omega))
  omega

theorem alturaResto {n h i : Nat} (hn : 1<n) (l : Regresa n n (n+1) 0 0 h)
    (g : Punto n i) (hi : i<h) : 16*iterar i (n%2^i) < 27*(n%2^i) := by
  have b := escalar (by omega : 0<n) (cociente (i:=i) (j:=i) l (by omega) (by omega)) g.2.2.1
  have d := longitud hn l g hi
  omega

theorem pendiente (n k : Nat) : 3^peso k n*n ≤ 2^k*iterar k n := by
  induction k with
  | zero => simp [peso,iterar]
  | succ k ih =>
    rw [(ultimo k n).2,(ultimo k n).1,Nat.pow_add,Nat.pow_succ,
      Nat.mul_assoc (2^k),Nat.mul_comm (3^peso k n),Nat.mul_assoc]
    rcases marcha (iterar k n) with ⟨a,b⟩|⟨a,b⟩
    · rw [a,Nat.pow_zero,Nat.one_mul,← b]
      exact ih
    · rw [a,Nat.pow_one,← b,Nat.mul_add,Nat.mul_left_comm (2^k) 3]
      omega

theorem completaVuelta {n h : Nat} (hn : 1<n) (pos : 0<h) (l : Regresa n n (n+1) 0 0 h) :
    ∃ i m b, i<h ∧ Punto n i ∧ 5*i < n%2^i ∧ 0<m ∧ m<n%2^i ∧
      0<b ∧ b<2^i ∧ b=16*3^(peso i n-3) ∧
      (∀ t, iterar 4 (m+b*t)=iterar i (n%2^i+2^i*t)) ∧
      ∀ j, 0<j → En n j Vecinos → i<j := by
  obtain ⟨i,_,hi,g,_,_,_,_,ret⟩ := visitaVuelta hn pos l
  let r := n%2^i
  have d : 1989627≤r := minimo hn l g hi
  have u : 16*iterar i r < 27*r := alturaResto hn l g hi
  have t : iterar i r%27=20 := by
    have a := mismoResto (n:=n) (i:=i) (j:=i) (residuoVuelta hn (by omega) l).2.1
      (by have := g.1; omega) (Nat.le_refl _)
    rw [marcaFinal g] at a
    exact a
  have w := (levantarHasta (n:=n) (i:=i) (j:=i) (Nat.le_refl _)).2
  have p : peso i n=peso i r := w
  have q : 3≤peso i r := by
    have z := (levantarHasta (n:=n) (i:=21) (j:=21) (Nat.le_refl _)).2
    rw [show 2^21=2097152 by decide,(residuoVuelta hn (by omega) l).2.1,
        show peso 21 1989627=14 by decide +kernel] at z
    have := pesoCrece (n:=n) (by have := g.1; omega : 21≤i)
    omega
  let s := iterar i r / 27
  let a := 3^(peso i r-3)
  have v : 3^peso i r=27*a := by
    calc
      3^peso i r = 3^(3+(peso i r-3)) := by rw [Nat.add_sub_of_le q]
      _ = 27*a := by rw [Nat.pow_add]
  have m : iterar i r = 27*s+20 := by unfold s; omega
  have b : 16*a<2^i := by
    have y := pendiente r i
    rw [v] at y
    have z := Nat.mul_lt_mul_of_pos_left u (show 0<2^i by exact Nat.pow_pos (by decide))
    apply (Nat.mul_lt_mul_right (show 0<r by omega)).mp
    rw [Nat.mul_left_comm (2^i) 16,Nat.mul_left_comm (2^i) 27] at z
    rw [Nat.mul_assoc 27] at y
    rw [Nat.mul_assoc 16]
    omega
  have ha : 0<a := Nat.pow_pos (by decide)
  refine ⟨i,16*s+11,16*a,hi,g,longitud hn l g hi,by omega,?_,by omega,b,?_,?_,ret⟩
  · change 16*s+11<r
    omega
  · rw [p]
  · intro u
    change iterar 4 _=iterar i (r+2^i*u)
    rw [(alzar i r u).1,v,m,show 16*s+11+16*a*u = 16*(s+a*u)+11 by
      rw [Nat.mul_add,← Nat.mul_assoc]; omega,cuatro,Nat.mul_add,← Nat.mul_assoc]
    omega

theorem completa {n h : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h) :
    ∃ i m b, i<h ∧ Punto n i ∧ 5*i < n%2^i ∧ 0<m ∧ m<n%2^i ∧
      0<b ∧ b<2^i ∧ b=16*3^(peso i n-3) ∧
      (∀ t, iterar 4 (m+b*t)=iterar i (n%2^i+2^i*t)) ∧
      ∀ j, 0<j → En n j Vecinos → i<j := by
  obtain ⟨a,r,w,c,d⟩ := hastaRetorno hn l
  obtain ⟨i,m,b,hi,u⟩ := completaVuelta a w d
  exact ⟨i,m,b,by omega,u⟩

#print axioms completaVuelta
#print axioms sinColision
#print axioms longitud
#print axioms completa
end Franjas
