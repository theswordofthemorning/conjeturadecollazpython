/- Relojes en todo entorno binario, con origen arbitrario. -/
import PositivasP

namespace PositivasP
open Salidas TresUnos PruebaM SieteRelojes

def Encuentro (x h : Nat) := ∃ d i j, 1≤d ∧ d≤7 ∧ i≤h ∧ j≤h ∧
    iterar i x=iterar j (destino x d)

def Equilibrio (x h : Nat) := ∃ d i, 1≤d ∧ d≤7 ∧ i≤h ∧
    iterar i x=iterar i (destino x d) ∧ peso i x=peso i (destino x d)+2*d

theorem orden_destino (x : Nat) {i j : Nat} (hi : i≤j) : destino x i≤destino x j := by
  have ha := escala x i
  have hb := escala x j
  have := Nat.mul_le_mul_right (4*x+1) (Nat.pow_le_pow_right (by decide : 0<9) hi)
  omega

theorem pequeno_iterado {x m h v i : Nat} (hi : i≤h) (hm : h≤m)
    (hu : 3^h*(x+1)≤2^m*v) : iterar i x<2^(m-h)*v := by
  have hh := Nat.le_trans (envolvente hi x).2 hu
  rw [show 2^m=2^h*2^(m-h) by rw [←Nat.pow_add,Nat.add_sub_of_le hm],Nat.mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_left hh (Nat.pow_pos (by decide))

theorem recuperar {x d h t i j : Nat} (hi : i≤h) (hj : j≤h)
    (ha : iterar i x<t) (hb : iterar j (destino x d)<t)
    (he : iterar i (x+2^h*t)=iterar j (destino (x+2^h*t) d)) :
    i=j ∧ iterar i x=iterar i (destino x d) ∧ peso i x=peso i (destino x d)+2*d := by
  have hf := sombra hi x t 0
  rw [Nat.pow_zero,Nat.one_mul,Nat.add_zero] at hf
  rw [hf,Dirigir.desplazar,Nat.mul_left_comm (9^d) (2^h),
    show 9^d=3^(2*d) by rw [Nat.pow_mul],sombra hj] at he
  obtain ⟨hg,hh⟩ := escalar ha hb he
  have hm : i=j := by omega
  subst j
  rw [hg] at he
  have hp := Nat.eq_of_mul_eq_mul_right (by omega : 0<t) (Nat.add_left_cancel he)
  exact ⟨rfl,hg,(Fuego.exponentes hp).2⟩

theorem elevar {x h : Nat} (he : Equilibrio x h) {m : Nat} (hm : h≤m) (v : Nat) :
    Encuentro (x+2^m*v) h := by
  obtain ⟨d,i,hd,hu,hi,hg,hp⟩ := he
  have hm' := Nat.le_trans hi hm
  refine ⟨d,i,i,hd,hu,hi,hi,?_⟩
  have hf := sombra hm' x v 0
  rw [Nat.pow_zero,Nat.one_mul,Nat.add_zero] at hf
  rw [hf,Dirigir.desplazar,Nat.mul_left_comm (9^d) (2^m),
    show 9^d=3^(2*d) by rw [Nat.pow_mul],sombra hm',hg,hp]

theorem equivalencia {x m h v : Nat} (hm : h≤m)
    (hv : 3^h*(destino x 7+1)≤2^m*v) :
    Encuentro (x+2^m*v) h ↔ Equilibrio x h := by
  refine ⟨?_,fun he => elevar he hm v⟩
  rintro ⟨d,i,j,hd,hu,hi,hj,he⟩
  have hc : x≤destino x 7 := by
    simpa only [Dirigir.destino_cero] using orden_destino x (by decide : 0≤7)
  have ha := pequeno_iterado hi hm (Nat.le_trans
    (Nat.mul_le_mul_left (3^h) (Nat.add_le_add_right hc 1)) hv)
  have hb := pequeno_iterado hj hm (Nat.le_trans
    (Nat.mul_le_mul_left (3^h) (Nat.add_le_add_right (orden_destino x hu) 1)) hv)
  have hz : 2^m*v=2^h*(2^(m-h)*v) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le hm]
  rw [hz] at he
  exact ⟨d,i,hd,hu,hi,(recuperar hi hj ha hb he).2⟩

#print axioms recuperar
#print axioms equivalencia

theorem mitad {x m k h v : Nat} (hk : destino x 7+1≤2^k) (hm : k+2*h≤m)
    (hv : 0<v) : Encuentro (x+2^m*v) h ↔ Equilibrio x h := by
  apply equivalencia (by omega)
  have hs : 3^h≤2^(2*h) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have hp := Nat.mul_le_mul hs hk
  rw [←Nat.pow_add,Nat.add_comm (2*h) k] at hp
  exact Nat.le_trans hp (Nat.le_trans (Nat.pow_le_pow_right (by decide) hm)
    (Nat.le_mul_of_pos_right _ hv))

theorem constante (x C : Nat) (hc : 0<C) :
    (∃ h, Equilibrio x h) ↔
    ∃ h, ∀ s, ∃ m t, s≤m ∧ 0<t ∧ Encuentro (x+2^m*(C*t)) h := by
  constructor
  · rintro ⟨h,he⟩
    exact ⟨h,fun s => ⟨s+h,1,by omega,by decide,elevar he (by omega) _⟩⟩
  rintro ⟨h,hu⟩
  let k := destino x 7
  obtain ⟨m,t,hm,ht,he⟩ := hu (k+2*h)
  exact ⟨h,(mitad Nat.lt_two_pow_self hm (Nat.mul_pos hc ht)).mp he⟩

theorem primer_salto (x m C : Nat) (hc : C%2=1) :
    ∃ t, 0<t ∧ Encuentro (x+2^m*(C*t)) (23*m+100) := by
  obtain ⟨l,w,hl,_,he⟩ := Dirigir.siete (A:=0) (x:=x) (t:=x+7) (by simp) hc m
  have hh : m+l≤23*m+100 := by unfold Dirigir.limite Dirigir.margen at hl; omega
  have hv := he 1
  dsimp only at hv
  rw [Nat.zero_add] at hv
  exact ⟨w+2^l*1,by have := Nat.two_pow_pos l; omega,1,m+l,m+l,by decide,by decide,hh,hh,hv⟩

theorem escala_lineal {x k m C : Nat} (hc : C%2=1) (hk : destino x 7+1≤2^k)
    (hm : k≤m) (hn : ¬∃ h, Equilibrio x h) :
    (∀ t, 0<t → ¬Encuentro (x+2^m*(C*t)) ((m-k)/2)) ∧
    (∃ t, 0<t ∧ Encuentro (x+2^m*(C*t)) (23*m+100)) := by
  refine ⟨?_,primer_salto x m C hc⟩
  intro t ht he
  have hp := Nat.mul_pos (show 0<C by omega) ht
  exact hn ⟨_,(mitad hk (by omega : k+2*((m-k)/2)≤m) hp).mp he⟩

theorem dos_mil : 2828%27=20 ∧ Banda.Acierto 2828 ∧ ¬∃ h, Equilibrio 2828 h := by
  refine ⟨by decide,⟨1,by decide,by decide,(opuestas pequeno (d:=1) (by decide) (by decide)).1⟩,?_⟩
  rintro ⟨h,d,i,hd,hu,_,he,_⟩
  exact (opuestas pequeno hd hu).2 i he

#print axioms mitad
#print axioms constante
#print axioms primer_salto
#print axioms escala_lineal
#print axioms dos_mil
end PositivasP
