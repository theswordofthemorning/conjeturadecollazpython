/- Qué ve realmente una progresión alrededor de un índice fijo. -/
import ProgresionesMersenne
import InicioTernario

namespace PruebaM
open Salidas TresUnos

def Estable (c b h : Nat) :=
  iterar h (Z c)=iterar h (Z b) ∧ peso h (Z c)+c=peso h (Z b)+b

theorem prolonga {c b l : Nat} (he : Estable c b l) {h : Nat} (hl : l≤h) :
    Estable c b h := by
  obtain ⟨hx,hp⟩ := he
  unfold Estable
  rw [show h=l+(h-l) by omega,sumar,sumar l _ (Z b),InicioTernario.peso_suma,
    InicioTernario.peso_suma l _ (Z b),hx]
  exact ⟨rfl,by omega⟩

theorem iterado_menor (c h : Nat) : iterar h (Z c) < 3^(c+h) := by
  have he := (envolvente (Nat.le_refl h) (Z c)).2
  rw [suma_uno,←Nat.pow_add,Nat.add_comm h c] at he
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<2) (n:=h))) he

theorem factor (m t : Nat) : ∃ q, 9^(2^m*t)=1+2^(m+3)*q := by
  have hh := Banda.periodo 1 (2^m*t) m
  have hl : 8≤2^(m+3) := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤m+3 by omega)
  rw [Nat.mul_one,Nat.mul_one,Nat.mul_mod_right,Nat.pow_zero,Nat.mod_eq_of_lt (by omega : 1<2^(m+3))] at hh
  have hv := Nat.mod_add_div (9^(2^m*t)) (2^(m+3))
  rw [hh] at hv
  exact ⟨_,hv.symm⟩

theorem grande {b h N q : Nat} (hn : b+2*h+1≤2*N) (he : 9^N=1+2^h*q) :
    3^(b+h)≤q := by
  have hh := Nat.pow_le_pow_right (by decide : 0<3) hn
  rw [show b+2*h+1=h+(b+h)+1 by omega,Nat.pow_succ,Nat.pow_add 3 h,Nat.pow_mul,
    show 3^2=9 by decide,he] at hh
  have ha : 0<3^h*3^(b+h) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hl := Nat.mul_le_mul_right (3^(b+h)) (Nat.pow_le_pow_left (by decide : 2≤3) h)
  exact Nat.le_of_mul_le_mul_left (by omega : 2^h*3^(b+h)≤2^h*q) (Nat.pow_pos (by decide))

theorem salida_vecina {N h q : Nat} (a : Nat) (he : 9^N=1+2^h*q) :
    iterar h (Z (a+2*N))=iterar h (Z a)+3^(peso h (Z a)+a)*q := by
  rw [levantar he,trasladar,←Nat.mul_assoc,←Nat.pow_add]

theorem vecindad {c b m t : Nat} (hc : c≤b) (hm : b+2*(m+3)+1≤2*2^m) (ht : 0<t) :
    let N := 2^m*t
    Corto (c+2*N) (b+2*N) (m+3) ↔ Estable c b (m+3) := by
  intro N
  have hn : b+2*(m+3)+1≤2*N :=
    Nat.le_trans hm (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ ht))
  obtain ⟨q,he⟩ := factor m t
  have hg := grande hn he
  have h1 := Nat.lt_of_lt_of_le (iterado_menor c (m+3))
    (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<3) (Nat.add_le_add_right hc (m+3))) hg)
  have h2 := Nat.lt_of_lt_of_le (iterado_menor b (m+3)) hg
  rw [simultaneo (by omega),salida_vecina c he,salida_vecina b he,iguales h1 h2]
  rfl

#print axioms prolonga
#print axioms vecindad

theorem constante {c b l : Nat} (he : Estable c b l) (m : Nat) (hm : l≤m+3)
    (t : Nat) : iterar l (Z (c+2*(2^m*t))) = iterar l (Z (b+2*(2^m*t))) := by
  obtain ⟨q,hq⟩ := factor m t
  obtain ⟨v,hv⟩ := Nat.pow_dvd_pow 2 hm
  rw [hv,Nat.mul_assoc] at hq
  rw [salida_vecina c hq,salida_vecina b hq,he.1,he.2]

theorem umbral (b : Nat) : ∃ m₀, ∀ m, m₀≤m → b+2*(m+3)+1≤2*2^m := by
  refine ⟨b+5,?_⟩
  intro m hm
  have hp := Nat.lt_two_pow_self (n:=m-2)
  have hh : 2^m=2^(m-2)*4 := by
    rw [show 2^(m-2)*4=2^(m-2+2) by rw [Nat.pow_add],Nat.sub_add_cancel (by omega)]
  omega

theorem acotado {c b : Nat} (hc : c≤b) :
    (∃ l, Estable c b l) ↔
    ∃ L, ∀ s, ∃ m t, s≤m ∧ 0<t ∧ Corto (c+2*(2^m*t)) (b+2*(2^m*t)) L := by
  constructor
  · rintro ⟨l,hl⟩
    refine ⟨l,?_⟩
    intro s
    exact ⟨s+l,1,by omega,by decide,l,l,Nat.le_refl _,Nat.le_refl _,constante hl _ (by omega) _⟩
  rintro ⟨L,hL⟩
  obtain ⟨m₀,hu⟩ := umbral b
  obtain ⟨m,t,hm,ht,i,j,hi,hj,he⟩ := hL (m₀+L)
  exact ⟨m+3,(vecindad hc (hu m (by omega)) ht).mp ⟨i,j,by omega,by omega,he⟩⟩

theorem lineal {c d m : Nat} (hm : c+d+2*(m+3)+1≤2*2^m)
    (hf : ¬∃ l, Estable c (c+d) l) :
    (∀ t, 0<t → ¬Corto (c+2*(2^m*t)) (c+d+2*(2^m*t)) (m+3)) ∧
    (∃ t, 0<t ∧ Corto (c+2*(2^m*t)) (c+d+2*(2^m*t)) (16*d+23*m+121)) := by
  constructor
  · intro t ht he
    exact hf ⟨m+3,(vecindad (by omega : c≤c+d) hm ht).mp he⟩
  obtain ⟨l,v,hl,_,he⟩ := progresion c d m
  exact ⟨v+2^l*1,by have := Nat.two_pow_pos l; omega,
    m+3+l,m+3+l,by omega,by omega,he 1⟩

#print axioms constante
#print axioms acotado
#print axioms lineal

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem casos :
    (iterar 500 (Z 32)=2 ∧ iterar 500 (Z 36)=2 ∧
      peso 500 (Z 32)=252 ∧ peso 500 (Z 36)=254) ∧
    (iterar 500 (Z 34)=2 ∧ iterar 500 (Z 38)=2 ∧
      peso 500 (Z 34)=256 ∧ peso 500 (Z 38)=252) ∧
    (iterar 333 (Z 50)=1 ∧ iterar 490 (Z 54)=1 ∧
      iterar 500 (Z 50)=2 ∧ iterar 500 (Z 54)=1) := by decide +kernel

theorem cero : ¬∃ h, Estable 32 36 h := by
  rintro ⟨h,hh⟩
  have hp := prolonga hh (show h≤500+h by omega)
  have he := hp.2
  obtain ⟨ha,hb,hc,hd⟩ := casos.1
  rw [InicioTernario.peso_suma,InicioTernario.peso_suma 500 h (Z 36),ha,hb,hc,hd] at he
  omega

theorem uno_estable : Estable 34 38 500 := by
  obtain ⟨ha,hb,hc,hd⟩ := casos.2.1
  exact ⟨ha.trans hb.symm,by rw [hc,hd]⟩

theorem opuestos (h : Nat) : iterar h 1≠iterar h 2 := by
  have hp := (uno h).1
  have hq := (uno (h+1)).1
  rw [iterar,show T 1=2 by decide] at hq
  omega

theorem nueve (h : Nat) : iterar h (Z 50)≠iterar h (Z 54) := by
  intro he
  have hh : iterar (500+h) (Z 50)=iterar (500+h) (Z 54) := by
    rw [Nat.add_comm,sumar,sumar h 500 (Z 54),he]
  obtain ⟨_,_,ha,hb⟩ := casos.2.2
  rw [sumar,sumar 500 h (Z 54),ha,hb] at hh
  exact opuestos h hh.symm

theorem nueve_lineal {m : Nat} (hm : 6≤m) :
    (∀ t, 0<t → ¬Corto (50+2*(2^m*t)) (54+2*(2^m*t)) (m+3)) ∧
    (∃ t, 0<t ∧ Corto (50+2*(2^m*t)) (54+2*(2^m*t)) (23*m+185)) := by
  have hu : 54+2*(m+3)+1≤2*2^m := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hh : m=5
      · subst m; decide
      have := ih (by omega)
      rw [Nat.pow_succ]
      omega
  rw [show 23*m+185=16*4+23*m+121 by omega]
  apply lineal (c:=50) (d:=4) hu
  exact fun ⟨h,hh⟩ => nueve h hh.1

#print axioms casos
#print axioms cero
#print axioms uno_estable
#print axioms nueve
#print axioms nueve_lineal
end PruebaM
