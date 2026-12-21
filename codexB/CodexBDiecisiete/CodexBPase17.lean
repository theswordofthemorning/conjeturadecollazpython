import CodexBPotencial
import CodexBSalto17
import CodexBPase

/- Codex B. Reducción al bloque final de 7r impares sin fijar
   de antemano la profundidad del bloque, la precisión ni el reloj. -/
namespace CodexBPase17
open Salidas Reinicios PrecioLibre UltimoImpar
open CodexBPotencial

theorem complemento {d y v m : Nat} (e : iterar d y+17=3^m*v)
    (p : peso d y≤m) :
    ∃ b, y+b=2^d*(3^(m-peso d y)*v) ∧ seguir d b=17 ∧
      (imp d b).length=peso d y := by
  let a := 3^(m-peso d y)*v
  have g : 3^peso d y*a=3^m*v := by
    unfold a; rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le p]
  have t : y<2^d*a := by
    by_contra! h
    have q:=alzar d (y-2^d*a) a
    rw [Nat.sub_add_cancel h] at q
    have q1:=q.1
    rw [←q.2] at q1
    omega
  have u : y+(2^d*a-y)=2^d*a := by omega
  obtain ⟨w,s,-⟩:=mismo d u
  rw [g,←e] at s
  exact ⟨_,u,Nat.add_left_cancel s,w⟩

theorem pendiente {d b p : Nat} (h : seguir d b=17) (e : (imp d b).length=p) :
    11*p≤7*d := by
  have t:=control h
  rw [e] at t
  have a:=(CodexBPotencial.paso b).1 (piso h)
  have g:=Nat.le_of_mul_le_mul_right (Nat.le_trans
    (Nat.mul_le_mul_left _ a.1) t) (by decide : 0<17^11)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp g

theorem mismoPrecio {d p r b : Nat} (h : seguir d b=17) (f : (imp d b).length=p)
    (a : p≤7*r) (q : 2^d*3^(7*r)≤2^(11*r)*3^p) :
    d=11*r ∧ p=7*r ∧ b=17 := by
  have k:=pendiente h f
  let w:=7*r-p
  have e : 7*r=w+p := by unfold w; omega
  have t : 2^d*3^w≤2^(11*r) := by
    rw [e,Nat.pow_add,←Nat.mul_assoc] at q
    exact Nat.le_of_mul_le_mul_right q (Nat.pow_pos (by decide))
  have dp : d≤11*r :=
    (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      (le_trans (Nat.le_mul_of_pos_right (2^d) (Nat.pow_pos (by decide))) t)
  let n:=11*r-d
  have ed : 11*r=d+n := by unfold n;omega
  have j : 3^w≤2^n := by
    rw [ed,Nat.pow_add] at t
    exact Nat.le_of_mul_le_mul_left t (Nat.pow_pos (by decide))
  have nw : 7*n≤11*w := by omega
  have z : n=0 := by
    by_contra! l
    have i:=Nat.pow_lt_pow_left (by decide : 2^11<3^7) l
    rw [←Nat.pow_mul,←Nat.pow_mul] at i
    have g:=Nat.pow_le_pow_left j 11
    rw [←Nat.pow_mul, ←Nat.pow_mul,Nat.mul_comm n,Nat.mul_comm w] at g
    exact (Nat.not_le_of_gt i) (le_trans (Nat.pow_le_pow_right (by decide) nw) g)
  have u : w=0 := by
    rw [z,Nat.pow_zero] at j
    exact Nat.eq_zero_of_le_zero ((Nat.pow_le_pow_iff_right (by decide : 1<3)).mp j)
  have r1 : d=11*r := by omega
  have p1 : p=7*r := by omega
  have g:=control h
  rw [f,show 11*p=7*d by omega] at g
  exact ⟨r1,p1,((CodexBPotencial.paso b).1 (piso h)).2.1
    (Nat.le_of_mul_le_mul_left g (Nat.pow_pos (by decide)))⟩

theorem superaPrecio {r x v d y : Nat}
    (e : x+17=2^(11*r)*v) (w : iterar d y=iterar (11*r) x)
    (p : precio (11*r) (7*r) d (peso d y) x y) : 7*r<peso d y := by
  have f : iterar d y+17=3^(7*r)*v := by
    rw [w,Nat.pow_mul];rw [Nat.pow_mul] at e; exact repetir vuelta17 r x v e
  by_contra! m
  obtain ⟨b,k,l,g⟩:=complemento f m
  obtain ⟨d1,y1,b1⟩:=mismoPrecio l g m p.1
  rw [b1,y1,d1,Nat.sub_self,Nat.pow_zero,Nat.one_mul,←e] at k
  have := p.2 (by rw [y1,d1])
  omega


def prueba (r v u : Nat) : Prop :=
  ∃ t q y b, b%2=1 ∧ seguir (q+11*r) b=17 ∧
    (imp (q+11*r) b).length=7*r ∧ iterar t y+b=2^(q+11*r)*v ∧
    peso t y≤u ∧ 2^(t+q)<3^peso t y

theorem criterio {r x v u : Nat} (hp : 0<r) (e : x+17=2^(11*r)*v) :
    pase (11*r) (7*r) u x (iterar (11*r) x) ↔ prueba r v u := by
  have h : iterar (11*r) x+17=3^(7*r)*v := by
    rw [Nat.pow_mul]; rw [Nat.pow_mul] at e; exact repetir vuelta17 r x v e
  constructor
  · rintro ⟨d,y,w,g,p⟩
    have l:=superaPrecio e w p
    obtain ⟨t,a,h1,h2,h3⟩:=CodexBPase.tomar (n:=7*r) (Nat.le_of_lt l) (by omega)
    rw [h1,sumar] at w
    rw [h1,IntervaloVisita.suma,h2] at g l
    rw [←w,←h2] at h
    obtain ⟨b,b1,b2,b3⟩:=complemento h (Nat.le_refl _)
    rw [Nat.sub_self,Nat.pow_zero,Nat.one_mul] at b1
    have s:=pendiente b2 (b3.trans h2)
    let q:=a-11*r
    have fq : a=q+11*r := by unfold q;omega
    have bo : b%2=1 := by
      have bol : 2^a*v=2*(2^(a-1)*v) := by
        rw [←Nat.mul_assoc,←Nat.pow_succ',show (a-1).succ=a by omega]
      omega
    refine ⟨t,q,y,b,bo,fq ▸ b2,?_,?_,by omega,?_⟩
    · rw [←fq,b3,h2]
    · rw [←fq];exact b1
    have a1:=p.1
    rw [h1,IntervaloVisita.suma,h2,fq,←Nat.add_assoc,Nat.pow_add 2 (t+q),
      Nat.pow_add 3 (peso t y),←Nat.mul_assoc (2^(11*r)),Nat.mul_comm (2^(t+q))] at a1
    have a2:=Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right a1
      (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
    have a3:=CodexBPase.impar (t+q)
    have m : 3^peso t y%3=0 := by
      rw [show peso t y=peso t y-1+1 by omega,Nat.pow_succ];omega
    omega
  rintro ⟨t,q,y,b,_,b2,b3,b1,u1,u2⟩
  obtain ⟨k,f,_⟩:=mismo (q+11*r) b1
  rw [b3] at k
  rw [←k,b2,←h] at f
  have d : peso (t+(q+11*r)) y = peso t y+7*r := by
    rw [IntervaloVisita.suma,←k]
  refine ⟨t+(q+11*r),y,?_,by omega,?_⟩
  · rw [sumar];exact Nat.add_right_cancel f
  have g : 2^(t+(q+11*r))*3^(7*r)<2^(11*r)*3^peso (t+(q+11*r)) y := by
    rw [d,←Nat.add_assoc,Nat.pow_add 2 (t+q),Nat.pow_add 3 (peso t y),
        ←Nat.mul_assoc (2^(11*r)),Nat.mul_comm (2^(t+q))]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left u2 (Nat.pow_pos (by decide)))
      (Nat.pow_pos (by decide))
  exact ⟨Nat.le_of_lt g,fun i=>False.elim (Nat.ne_of_lt g i)⟩

#print axioms complemento
#print axioms pendiente
#print axioms mismoPrecio
#print axioms superaPrecio
#print axioms criterio
end CodexBPase17
