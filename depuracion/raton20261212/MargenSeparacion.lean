/- Separación de los dos relojes en vecinos positivos. Sólo enteros. -/
import MargenP
namespace SeparacionP
open Salidas TresUnos SieteRelojes

theorem crece (i x : Nat) (hx : 0<x) :
    0<iterar i x ∧ 3^i*iterar i x≤2^i*(3^(peso i x)*x) := by
  induction i generalizing x with
  | zero => simp [iterar,peso,hx]
  | succ i ih =>
    have ht : 0<T x := by unfold T; split <;> omega
    have hs : 3*T x ≤ 2*(3^(x%2)*x) := by
      rcases (show x%2=0 ∨ x%2=1 by omega) with he|he <;>
        unfold T <;> rw [he] <;> simp <;> omega
    obtain ⟨hp,hh⟩ := ih _ ht
    rw [iterar,peso,Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ' (n:=i),Nat.pow_add]
    refine ⟨hp,Nat.le_trans (Nat.mul_le_mul_left 3 hh) ?_⟩
    rw [Nat.mul_left_comm 3 (2^i),Nat.mul_left_comm 3 (3^_),
      Nat.mul_assoc 2, Nat.mul_left_comm 2 (2^i),Nat.mul_assoc (3^_),
      Nat.mul_left_comm 2 (3^_)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)

theorem cola (r A B : Nat) (ha : 0<A) :
    ∃ q, q=peso r (A+B) ∧ q≤r ∧ 3^q*B ≤ 2^r*iterar r (A+B) ∧
      2^r*iterar r (A+B) ≤ 3^q*(B+2^r*A) := by
  induction r with
  | zero => exact ⟨0,rfl,Nat.le_refl _,by simp [iterar],by simp [iterar,Nat.add_comm]⟩
  | succ r ih =>
    obtain ⟨q,hp,hq,hl,hu⟩ := ih
    let z := iterar r (A+B)
    have hm : 2^r≤3^q*(2^r*A) :=
      Nat.le_trans (Nat.le_mul_of_pos_right _ ha) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    rw [sumar r 1,Nat.pow_succ,Nat.mul_assoc]
    rw [InicioTernario.peso_suma r 1]
    change ∃ p, p=peso r (A+B)+(0+z%2) ∧ p≤r+1 ∧ 3^p*B ≤ 2^r*(2*T z) ∧ 2^r*(2*T z) ≤ 3^p*(B+2^r*2*A)
    change 3^q*B ≤ 2^r*z at hl
    change 2^r*z ≤ 3^q*(B+2^r*A) at hu
    rw [Nat.mul_add] at hu
    have hv : 2^r*2*A=2*(2^r*A) := by rw [Nat.mul_comm (2^r) 2,Nat.mul_assoc]
    by_cases hh : z%2=0
    · refine ⟨q,by omega,by omega,?_⟩
      rw [show 2*T z=z by unfold T; rw [if_pos hh]; omega,hv,
          Nat.mul_add,Nat.mul_left_comm (3^q) 2]
      omega
    refine ⟨q+1,by omega,by omega,?_⟩
    rw [show 2*T z=3*z+1 by unfold T; rw [if_neg hh]; omega,hv,Nat.pow_succ',
      Nat.mul_assoc,Nat.mul_assoc 3 (3^q),Nat.mul_add (2^r),Nat.mul_one,
      Nat.mul_left_comm (2^r) 3,Nat.mul_add (3^q),Nat.mul_left_comm (3^q) 2]
    constructor
    · exact Nat.le_trans (Nat.mul_le_mul_left 3 hl) (Nat.le_add_right _ _)
    have := Nat.mul_le_mul_left 3 hu
    omega

#print axioms crece
#print axioms cola

theorem prefijo {i m x : Nat} (hi : i≤m) (hx : 0<x) :
    3^m*iterar i x ≤ 2^(m-i)*3^(peso i x)*(2^m*x) := by
  have ht : 3^(m-i)≤2^(m-i)*2^(m-i) := by
    rw [←Nat.pow_add,←Nat.two_mul,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hs := Nat.mul_le_mul ht (crece i x hx).2
  rw [←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel hi] at hs
  apply Nat.le_trans hs
  rw [show 2^m=2^(m-i)*2^i by rw [←Nat.pow_add,Nat.sub_add_cancel hi]]
  exact Nat.le_of_eq (by ac_rfl)

def Cotas (G U E z : Nat) := G*U≤z ∧ z≤G*(U+E)

theorem encerrar {u m r k x : Nat} (hu : u≤m) (hr : r≤k) (hx : 0<x) (t : Nat) :
    ∃ p, p=peso (u+r) (x+2^m*t) ∧ p≤u+r ∧ Cotas (2^(m+k-(u+r))*3^p) (3^m*t) (2^(m+k)*x)
       (2^k*3^m*iterar (u+r) (x+2^m*t)) := by
  let a := iterar u x
  let b := 2^(m-u)*3^(peso u x)*t
  have hp : iterar u (x+2^m*t)=a+b := by
    rw [show 2^m=2^u*2^(m-u) by rw [←Nat.pow_add,Nat.add_sub_of_le hu],
        Nat.mul_assoc,trasladar,Nat.mul_left_comm,←Nat.mul_assoc]
  have hs : peso u (x+2^m*t)=peso u x := by
    rw [show 2^m=2^u*2^(m-u) by rw [←Nat.pow_add,Nat.add_sub_of_le hu],
      Nat.mul_assoc,Transporte.peso_correr]
  rw [InicioTernario.peso_suma,sumar,hp,hs]
  obtain ⟨q,he,hq,hl,hh⟩ := cola r a b (crece u x hx).1
  let g := 2^(m+k-(u+r))*3^(peso u x+q)
  let c := 2^(k-r)*3^m
  have eq : c*(2^r*iterar r (a+b)) = 2^k*3^m*iterar r (a+b) := by
    rw [show 2^k=2^(k-r)*2^r by rw [←Nat.pow_add,Nat.sub_add_cancel hr]]
    unfold c
    ac_rfl
  have eg : c*(3^q*b)=g*(3^m*t) := by
    unfold g b c
    rw [show m+k-(u+r)=(m-u)+(k-r) by omega,Nat.pow_add,Nat.pow_add]
    ac_rfl
  have ha : c*(3^q*(2^r*a))≤g*(2^(m+k)*x) := by
    have hs : 3^m*a≤2^(m-u)*3^(peso u x)*(2^m*x) := prefijo hu hx
    have hv := Nat.mul_le_mul_left (2^(k-r)*3^q*2^r) hs
    apply Nat.le_trans (Nat.le_of_eq (by unfold c; ac_rfl :
      c*(3^q*(2^r*a))=2^(k-r)*3^q*2^r*(3^m*a))) (Nat.le_trans hv _)
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2^(k-r)*3^q)
      (Nat.pow_le_pow_right (by decide : 0<2) hr)))
    unfold g
    rw [show m+k-(u+r)=(m-u)+(k-r) by omega,Nat.pow_add,Nat.pow_add,Nat.pow_add]
    exact Nat.le_of_eq (by ac_rfl)
  refine ⟨peso u x+q,by rw [he],Nat.add_le_add (Dirigir.peso_le _ _) hq,?_⟩
  unfold Cotas
  rw [←eq,show 2^(m+k-(u+r))*3^(peso u x+q)=g by rfl, Nat.mul_add g,←eg]
  rw [Nat.mul_add] at hh
  have hv := Nat.mul_le_mul_left c hh
  rw [Nat.mul_add] at hv
  exact ⟨Nat.mul_le_mul_left _ hl,Nat.le_trans hv (Nat.add_le_add_left ha _)⟩

#print axioms encerrar

theorem escalar {g u e f z p : Nat} (hp : 0<p) (he : e≤f)
    (hc : Cotas g (p*u) e z) : Cotas (g*p) u f z := by
  unfold Cotas
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_add p]
  exact ⟨hc.1,Nat.le_trans hc.2 (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.le_trans he (Nat.le_mul_of_pos_left _ hp)) _))⟩

theorem rama {x d i m k : Nat} (hx : 0<x) (hd : d≤7) (hi : i≤m+k) (v : Nat) :
    let y := destino (x+2^m*v) d
    let p := peso i y+2*d
    p≤m+k+14 ∧ Cotas (2^(m+k-i)*3^p) (3^m*v) (2^(m+k)*destino x 7)
      (2^k*3^m*iterar i y) := by
  dsimp only
  have ho := PositivasP.orden_destino x (Nat.zero_le d)
  rw [Dirigir.destino_cero] at ho
  let u := min i m
  obtain ⟨p,he,hp,h⟩ := encerrar (m:=m) (u:=u) (r:=i-u) (k:=k)
    (by unfold u; omega) (by unfold u; omega) (Nat.lt_of_lt_of_le hx ho) (9^d*v)
  rw [show u+(i-u)=i by unfold u; omega] at he hp h
  rw [Dirigir.desplazar,Nat.mul_left_comm (9^d) (2^m),← he]
  refine ⟨by omega,?_⟩
  rw [Nat.pow_add,Nat.pow_mul,←Nat.mul_assoc]
  rw [Nat.mul_left_comm (3^m) (9^d)] at h
  exact escalar (p:=9^d) (Nat.pow_pos (by decide))
    (Nat.mul_le_mul_left _ (PositivasP.orden_destino x hd)) h

def Separados (N D : Nat) := ∀ a b c e : Nat, a≤N → b≤N → c≤N → e≤N →
  2^a*3^b<2^c*3^e → 2^a*3^b*(D+1)≤2^c*3^e*D

theorem excluir {A B D U E z : Nat} (ha : 0<A) (hs : A*(D+1)≤B*D)
    (hc : Cotas A U E z) (hd : Cotas B U E z) (hl : D*E<U) : False := by
  have hh := Nat.le_trans hd.1 hc.2
  have hv := Nat.mul_le_mul_right U hs
  rw [Nat.mul_right_comm B D U] at hv
  have ht := Nat.le_trans hv (Nat.mul_le_mul_right D hh)
  rw [Nat.mul_assoc,Nat.mul_assoc] at ht
  have hj := Nat.le_of_mul_le_mul_left ht ha
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.mul_comm U,Nat.mul_comm E] at hj
  omega


theorem separar {x d i j m k v D : Nat} (hx : 0<x) (hd : d≤7)
    (hi : i≤m+k) (hj : j≤m+k) (hs : Separados (m+k+14) D)
    (hl : D*(2^(m+k)*destino x 7)<3^m*v)
    (he : iterar i (x+2^m*v)=iterar j (destino (x+2^m*v) d)) :
    i=j ∧ peso i (x+2^m*v)=peso j (destino (x+2^m*v) d)+2*d := by
  obtain ⟨hp,ha⟩ := rama hx (Nat.zero_le 7) hi v
  rw [Dirigir.destino_cero, Nat.mul_zero, Nat.add_zero] at hp ha
  obtain ⟨hq,hb⟩ := rama hx hd hj v
  rw [he] at ha
  let p := peso i (x+2^m*v)
  let q := peso j (destino (x+2^m*v) d)+2*d
  rcases Nat.lt_trichotomy (2^(m+k-i)*3^p) (2^(m+k-j)*3^q) with ht|ht|ht
  · exact False.elim (excluir (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      (hs _ _ _ _ (by omega) hp (by omega) hq ht) ha hb hl)
  · obtain ⟨hi',hp'⟩ := Fuego.exponentes ht
    exact ⟨by omega,hp'⟩
  · exact False.elim (excluir (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      (hs _ _ _ _ (by omega) hq (by omega) hp ht) hb ha hl)

open PositivasP

theorem justo {x m v D : Nat} (hx : 0<x) (hs : Separados (m+14) D)
    (hl : D*(2^m*destino x 7)<3^m*v) :
    Encuentro (x+2^m*v) m ↔ Equilibrio x m := by
  constructor
  · rintro ⟨d,i,j,hd,hu,hi,hj,he⟩
    obtain ⟨hij,hp⟩ := separar (k:=0) hx hu hi hj hs hl he
    subst j
    have h1 := sombra hi x v 0
    rw [Nat.pow_zero,Nat.one_mul,Nat.add_zero] at h1
    have hm : 2^m=2^i*2^(m-i) := by rw [←Nat.pow_add,Nat.add_sub_of_le hi]
    rw [Dirigir.desplazar,Nat.mul_left_comm (9^d) (2^m),hm,
      Nat.mul_assoc (2^i),Nat.mul_assoc (2^i),Transporte.peso_correr,
      Transporte.peso_correr] at hp
    rw [h1,Dirigir.desplazar,Nat.mul_left_comm (9^d) (2^m),show 9^d=3^(2*d) by rw [Nat.pow_mul],
      sombra hi,hp] at he
    exact ⟨d,i,hd,hu,hi,Nat.add_right_cancel he,hp⟩
  · exact fun h => elevar h (Nat.le_refl m) v

#print axioms separar
#print axioms justo
end SeparacionP
