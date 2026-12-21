import HormigasTorre

namespace HormigasCasilla
open HormigasPaso HormigasTorre Salidas Reinicios

def masa (g d : Int) := d.natAbs + 3^g.natAbs

/- El incremento del peso máximo de las dos órbitas es e,
   el del mínimo es i+b-e. -/
theorem masa_paso (g d : Int) (i : Nat) (hi : i < 2) :
    let b:=otro d i
    let e:=exponente g i b
    2^(i+b-e)*masa (altura g d i) (cambio g d i) ≤ 3^e*masa g d := by
  have f:=doble g d i
  have zeta : otro d i=0 ∨ otro d i=1 := by unfold otro; omega
  have a : 0<(3:Nat)^g.natAbs := Nat.pow_pos (by decide)
  have hb : otro d i < 2 := by unfold otro; omega
  have dif : i≠otro d i → 1≤d.natAbs := by unfold otro; omega
  have sube (h : i≠otro d i) : 0<d.natAbs := dif h
  dsimp only [masa,altura]
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
    rcases zeta with z|z <;>
    rw [z] at f ⊢
  · rw [show nivel g 0 0=g by unfold nivel; omega,
        show exponente g 0 0=0 by unfold exponente nivel; omega]
    rw [show exponente g 0 0=0 by unfold exponente nivel; omega,
        fijo,show P 0=1 by rfl] at f
    omega
  · have hd:=sube (by omega)
    by_cases u : g<0
    · have h : g.natAbs=(nivel g 0 1).natAbs+1 := by unfold nivel; omega
      rw [h,Nat.pow_succ] at a ⊢
      have e : exponente g 0 1=0 := by unfold exponente nivel; omega
      have v : (-(nivel g 0 1)).toNat=(nivel g 0 1).natAbs := by unfold nivel; omega
      rw [e,fijo,v,show P 0=1 by rfl,P] at f
      rw [e]
      omega
    · have h : (nivel g 0 1).natAbs=g.natAbs+1 := by unfold nivel; omega
      have e : exponente g 0 1=1 := by unfold exponente nivel; omega
      have v : (-(nivel g 0 1)).toNat=0 := by unfold nivel; omega
      rw [e,fijo,v,show P 1=3 by rfl,show P 0=1 by rfl] at f
      rw [e,h,Nat.pow_succ]
      omega
  · have hd:=sube (by omega)
    by_cases u : 0<g
    · have h : g.natAbs=(nivel g 1 0).natAbs+1 := by unfold nivel; omega
      rw [h,Nat.pow_succ] at a ⊢
      have e : exponente g 1 0=0 := by unfold exponente nivel; omega
      have v : (nivel g 1 0).toNat=(nivel g 1 0).natAbs := by unfold nivel; omega
      rw [e,fijo,v,show P 0=1 by rfl,P] at f
      rw [e]
      unfold P at f
      omega
    · have h : (nivel g 1 0).natAbs=g.natAbs+1 := by unfold nivel; omega
      have e : exponente g 1 0=1 := by unfold exponente nivel; omega
      have v : (nivel g 1 0).toNat=0 := by unfold nivel; omega
      rw [e,fijo,v,show P 1=3 by rfl,show P 0=1 by rfl] at f
      rw [e,h,Nat.pow_succ]
      omega
  · have h : nivel g 1 1=g := by unfold nivel; omega
    have e : exponente g 1 1=1 := by unfold exponente nivel; omega
    rw [e,h]
    rw [e,fijo,h,show P 1=3 by rfl] at f
    by_cases u : 0≤g
    · rw [show (-g).toNat=0 by omega,show g.toNat=g.natAbs by omega,
          show P 0=1 by rfl,P] at f
      omega
    · rw [show (-g).toNat=g.natAbs by omega,show g.toNat=0 by omega,
          show P 0=1 by rfl,P] at f
      omega

theorem cuenta (a b i u : Nat) (hi : i<2) (hu : u<2) :
    let g:=(b:Int)-a
    let e:=exponente g i u
    max (a+i) (b+u) = e + max a b ∧
    min (a+i) (b+u) = i+u-e + min a b := by
  dsimp only [exponente,nivel]
  omega

theorem puesto (j x : Nat) :
    peso (j+1) x=peso j x+iterar j x%2 := by
  induction j generalizing x with
  | zero => simp [peso,iterar]
  | succ j ih =>
    change x%2 + peso (j+1) (T x) = x%2 + peso j (T x) + iterar j (T x)%2
    rw [ih,Nat.add_assoc]

theorem masa_inicial (j x y : Nat) :
    let a:=peso j x
    let b:=peso j y
    let g:=(b:Int)-a
    ∃ d, rel g d (iterar j x) (iterar j y) ∧
      2^min a b * masa g d ≤ 3^max a b * (((y:Int)-x).natAbs+1) := by
  induction j with
  | zero =>
    refine ⟨(y:Int)-x,?_,?_⟩
    · simp [rel,peso,iterar,P]
      omega
    simp [masa,peso]
  | succ j ih =>
    dsimp only at ih ⊢
    obtain ⟨d,h,c⟩:=ih
    let a:=peso j x
    let b:=peso j y
    let g:=(b:Int)-a
    let i:=iterar j x%2
    let u:=iterar j y%2
    let e:=exponente g i u
    have hi : i<2 := by unfold i; omega
    have hu : u<2 := by unfold u; omega
    have eq : otro d i=u := (mismo_bit h).symm
    have dif : ((↑(b+u):Int)-↑(a+i))=altura g d i := by
      unfold altura nivel
      rw [eq]
      unfold g
      omega
    obtain ⟨m,n⟩:=cuenta a b i u hi hu
    have r:=masa_paso g d i hi
    dsimp only at r
    rw [eq] at r
    rw [puesto,puesto,dif,sumar,sumar j 1 y,m,n,Nat.pow_add,Nat.pow_add]
    refine ⟨cambio g d i,HormigasPaso.paso h,?_⟩
    change 2^(i+u-e)*2^min a b*masa (altura g d i) (cambio g d i) ≤
      3^e*3^max a b*(((y:Int)-x).natAbs+1)
    rw [Nat.mul_comm _ (2^_),Nat.mul_assoc,Nat.mul_assoc (3^e)]
    refine Nat.le_trans (Nat.mul_le_mul_left _ r) ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ c

theorem peso_cabe (j x : Nat) : peso j x ≤ j := by
  induction j with
  | zero => simp [peso]
  | succ j ih => rw [puesto]; omega

theorem situado (j x y a : Nat) :
    let g:=(peso j y:Int)-peso j x
    let k:=g.natAbs
    let f:=max (peso j x) (peso j y)+k
    ∃ u ≤ coste k, ∃ e d : Int,
      2^f*(e.natAbs+1) ≤ 3^f*(((y:Int)-x).natAbs+1) ∧
      (∀ t, rel g d (iterar j x+(3^peso j x*a)*t) (iterar j y+(3^peso j y*a)*t)) ∧
      ∀ n, Fuerza n 0 e → Fuerza (u+n) g d := by
  let g:=(peso j y:Int)-peso j x
  let k:=g.natAbs
  let b:=min (peso j x) (peso j y)
  let c:=max (peso j x) (peso j y)
  obtain ⟨d,h,r⟩:=masa_inicial j x y
  obtain ⟨u,hu,e,hc,baja⟩:=ajustar g d
  refine ⟨u,hu,e,d,?_,?_,baja⟩
  · have z : c+k=b+2*k := by unfold c b k g; omega
    change 2^(c+k)*(e.natAbs+1) ≤ 3^(c+k)*(((y:Int)-x).natAbs+1)
    rw [Nat.pow_add 3,z,Nat.pow_add,Nat.pow_mul,Nat.mul_assoc,Nat.mul_comm (3^c),Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ hc) ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ r
  obtain ⟨m,hm⟩:=iniciales x y a j
  have e0:=hm 0
  simp only [Nat.mul_zero,Nat.add_zero,rel] at e0
  unfold rel at h
  have : d=m := by omega
  rw [this]
  exact hm
theorem crecer {b c : Nat} (h : b ≤ c) {d e : Nat} (q : 2^b*e≤3^b*d) :
    2^c*e ≤ 3^c*d := by
  induction h with
  | refl => exact q
  | step _ ih =>
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide) ih

theorem cabe {n f d e : Nat} (h : 2^f*e ≤ 3^f*d)
    (p : 3^n*(3^f*d)^5 ≤ 32^n*(2^f)^5) : 3^n*e^5 ≤ 32^n := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<(2^f)^5 from Nat.pow_pos (Nat.pow_pos (by decide)))
  rw [Nat.mul_assoc,Nat.mul_comm (e^5),←Nat.mul_pow]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 5)) p

def Cero : Prop := ∀ (n : Nat) (d : Int), 3^n*d.natAbs^5 ≤ 32^n → Fuerza (n+10) 0 d

def Encuentro (j x y a l : Nat) : Prop :=
  ∃ r < 2^l, ∀ q, let s:=2^j*a*(r+2^l*q)
    iterar (j+l) (x+s) = iterar (j+l) (y+s) ∧
    peso (j+l) (x+s) = peso (j+l) (y+s)

theorem casilla (cero : Cero) (j x y a n f : Nat) (ha : a%2=1)
    (hf : max (peso j x) (peso j y)+((peso j y:Int)-peso j x).natAbs ≤ f)
    (p : 3^n*(3^f*(((y:Int)-x).natAbs+1))^5 ≤ 32^n*(2^f)^5) :
    ∃ l ≤ coste ((peso j y:Int)-peso j x).natAbs+n+10, Encuentro j x y a l := by
  obtain ⟨u,hu,e,d,h,ini,t⟩:=situado j x y a
  have h' := crecer hf h
  have r := cabe (Nat.le_trans (Nat.mul_le_mul_left _ (show e.natAbs≤e.natAbs+1 by omega)) h') p
  exact ⟨u+(n+10),by omega,a_casilla ha (t (n+10) (cero n e r)) ini⟩

theorem vecinos (cero : Cero) (j x a n : Nat) (ha : a%2=1)
    (p : 3^n*(3^(2*j)*2)^5 ≤ 32^n*(2^(2*j))^5) :
    ∃ l ≤ 7*j/2+n+10, Encuentro j (x+1) x a l := by
  have A:=peso_cabe j x
  have B:=peso_cabe j (x+1)
  have eq : ((x:Int)-(↑(x+1):Int)).natAbs+1=2 := by omega
  have q:=casilla cero j (x+1) x a n (2*j) ha (by omega) (by rw [eq]; exact p)
  obtain ⟨l,hl,hq⟩:=q
  have :=coste_total ((peso j x:Int)-peso j (x+1)).natAbs
  exact ⟨l,by omega,hq⟩

#print axioms masa_inicial
#print axioms situado
#print axioms casilla
#print axioms vecinos

theorem coste_crece {i j : Nat} (h : i≤j) : coste i ≤ coste j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [coste]; omega

theorem candidato (cero : Cero) (x a k n : Nat) (ha : a%2=1)
    (hk : ((peso 389 x:Int)-peso 389 (x+1)).natAbs ≤ k)
    (p : 3^n*(3^(389+k)*2)^5 ≤ 32^n*(2^(389+k))^5) :
    ∃ l ≤ coste k+n+10, Encuentro 389 (x+1) x a l := by
  have A:=peso_cabe 389 x
  have B:=peso_cabe 389 (x+1)
  have eq : ((x:Int)-(↑(x+1):Int)).natAbs+1=2 := by omega
  obtain ⟨l,hl,hq⟩:=casilla cero 389 (x+1) x a n (389+k) ha (by omega)
    (by rw [eq]; exact p)
  have :=coste_crece hk
  exact ⟨l,by omega,hq⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem todos (cero : Cero) (x a : Nat) (ha : a%2=1) :
    ∃ l ≤ 2035, Encuentro 389 (x+1) x a l := by
  have A:=peso_cabe 389 x
  have B:=peso_cabe 389 (x+1)
  have q:=candidato cero x a 389 668 ha (by omega) (by decide +kernel)
  rw [show coste 389+668+10=2035 by decide +kernel] at q
  exact q

theorem extension (i j x : Nat) : peso i x ≤ peso (i+j) x := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => rw [←Nat.add_assoc,puesto]; omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem cabecera (cero : Cero) (t a : Nat) (ha : a%2=1) :
    let x:=65534+65536*t
    ∃ l ≤ 1968, Encuentro 389 (x+1) x a l := by
  let x:=65534+65536*t
  have b : peso 16 x=15 := (alzar 16 65534 t).2.trans (by decide +kernel)
  have d : peso 16 (x+1)=16 := by
    rw [show x+1=65535+2^16*t by unfold x; omega,(alzar 16 65535 t).2]
    decide +kernel
  have A:=peso_cabe 389 x
  have B:=peso_cabe 389 (x+1)
  have C:=extension 16 373 x
  have D:=extension 16 373 (x+1)
  rw [show 16+373=389 by decide] at C D
  have q:=candidato cero x a 374 655 ha (by omega) (by decide +kernel)
  rw [show coste 374+655+10=1968 by decide +kernel] at q
  exact q

#print axioms todos
#print axioms cabecera
end HormigasCasilla
