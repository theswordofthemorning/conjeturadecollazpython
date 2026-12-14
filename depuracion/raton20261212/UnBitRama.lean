/- Tras la entrada de ambos en 1, basta mover un solo bit alto. -/
import VecinoRama
import FrecuenciaMersenne

namespace FrecuenciaRama
open Salidas TresUnos Copa PlazoRama

def punto (h x : Nat) := x+2^h

def unBit (x : Nat) := ∀ b, ∃ h, b≤h ∧
    Cita (h/10) (iterar h (punto h x)) (iterar h (729*punto h x))

def progresion (x : Nat) := ∃ H m, ∀ j,
    let h := H+4*(2^m*j)
    iterar (h+(m+3)) (punto h x)=iterar (h+(m+3)) (729*punto h x)

theorem girar {x h : Nat} (ht : ∃ a, a≤h ∧ iterar a x=1) (c j : Nat) :
    iterar (h+4*j) (x+2^(h+4*j)*c) =
    iterar h (x+2^h*(c*9^j)) := by
  obtain ⟨a,ha,hx⟩ := ht
  have he : iterar (h+4*j) x=iterar h x ∧ peso (h+4*j) x=peso h x+2*j := by
    rw [show h+4*j=a+(h-a+4*j) by omega,show h=a+(h-a) by omega,
      sumar a _ x,sumar a _ x,InicioTernario.peso_suma a _ x,InicioTernario.peso_suma a _ x,
      hx,(PruebaM.uno _).1,(PruebaM.uno _).1,(PruebaM.uno _).2,(PruebaM.uno _).2]
    omega
  rw [trasladar,trasladar,he.1,he.2,Nat.pow_add,Nat.pow_mul,Nat.mul_assoc,
      Nat.mul_comm _ c]

theorem preparar_bit (x h : Nat) : ∃ m w, w<2^m ∧ ∀ v,
    let t := x+2^h*(1+8*(w+2^m*v))
    iterar (h+(m+3)) t=iterar (h+(m+3)) (729*t) := by
  let a := x+2^h
  obtain ⟨m,w,_,hw,he⟩ := Dirigir.prolongar (a:=a) (b:=729*a) (t:=a) (s:=0) (p:=6)
    (u:=0) (v:=0) (G:=6) (C:=1) (by simp) (by decide) (by simp) (by decide)
    (by decide) (by decide) (by decide) (h+3)
  refine ⟨m,w,hw,?_⟩
  intro v
  have hr (t : Nat) : x+2^h*(1+8*t)=a+2^(h+3)*t := by
    unfold a
    rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.pow_add,Nat.mul_assoc]
  dsimp only
  rw [hr,Nat.mul_add 729,Nat.mul_left_comm 729 (2^(h+3)),show h+(m+3)=h+3+m by omega]
  simpa only [Nat.pow_zero,Nat.one_mul,Nat.mul_one,show 3^6=729 by decide] using he v

theorem vueltas {m w : Nat} (hw : w<2^m) :
    ∃ i, ∀ j, ∃ v, 9^(i+2^m*j)=1+8*(w+2^m*v) := by
  obtain ⟨i,t,_,he⟩ := Banda.acotado (w:=1) (r:=1+8*w) (k:=m) (by decide)
    (by omega) (by rw [Nat.pow_add]; omega)
  rw [Nat.mul_one,Nat.pow_add] at he
  refine ⟨i,?_⟩
  intro j
  obtain ⟨q,hq⟩ := PruebaM.factor m j
  refine ⟨t+9^i*q,?_⟩
  rw [Nat.pow_add,hq,Nat.pow_add,Nat.mul_add,Nat.mul_one,
    Nat.mul_left_comm (9^i),Nat.mul_add (2^m) t,Nat.mul_assoc (2^m) 8,
    Nat.mul_left_comm (2^m) 8]
  rw [Nat.mul_assoc (2^m) _ t,Nat.mul_left_comm (2^m) _ t] at he
  omega

theorem muchos {x : Nat} (hx : Llega x) (hy : Llega (729*x)) : progresion x := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  let h := a+b
  obtain ⟨m,w,hw,hv⟩ := preparar_bit x h
  obtain ⟨i,hi⟩ := vueltas hw
  refine ⟨h+4*i,m,?_⟩
  intro j
  obtain ⟨v,he⟩ := hi j
  let r := i+2^m*j
  have h1 := girar (x:=x) (h:=h) ⟨a,by unfold h; omega,ha⟩ 1 r
  have h2 := girar (x:=729*x) (h:=h) ⟨b,by unfold h; omega,hb⟩ 729 r
  have ht : 9^r=1+8*(w+2^m*v) := he
  rw [Nat.mul_one,Nat.one_mul,ht] at h1
  rw [ht] at h2
  have hu := hv v
  dsimp only at hu ⊢
  unfold punto
  rw [show h+4*i+4*(2^m*j)=h+4*r by unfold r; omega,
      Nat.mul_add 729,Nat.mul_comm 729 (2^_),sumar,sumar (h+4*r),h1,h2]
  rw [Nat.mul_add 729,Nat.mul_left_comm 729,sumar,sumar h] at hu
  exact hu

theorem tomar {x : Nat} (he : progresion x) : unBit x := by
  obtain ⟨H,m,he⟩ := he
  intro b
  let j := b+10*(m+3)
  let h := H+4*(2^m*j)
  have hj := Nat.le_mul_of_pos_left j (Nat.pow_pos (by decide : 0<2) (n:=m))
  have hl : m+3≤h/10 := by unfold h j at *; omega
  refine ⟨h,by unfold h j at *; omega,m+3,m+3,hl,hl,?_⟩
  rw [← sumar,← sumar]
  exact he j

theorem compara_bit {x : Nat} (h : unBit x) : Ambos x (729*x) := by
  apply compara (by decide : 0<1) (by decide : 0<729)
  intro b
  obtain ⟨i,hi,he⟩ := h b
  refine ⟨i,1,hi,by decide,?_⟩
  unfold punto at he
  rw [Nat.mul_add,Nat.mul_comm 729 (2^i)] at he
  simpa only [vecino,Nat.mul_one] using he

theorem collatz_bit {p : Nat} (hp : 1≤p) : CotaRama.Ley ↔
    ∀ k, Resta729 p k → unBit (base p k) := by
  constructor
  · intro h k _
    exact tomar (muchos (h _ (by unfold base; omega)) (h _ (by unfold base; omega)))
  intro h
  exact (frecuencia hp).mpr (fun k hk => compara_bit (h k hk))

theorem collatz_progresion {p : Nat} (hp : 1≤p) : CotaRama.Ley ↔
    ∀ k, Resta729 p k → progresion (base p k) := by
  constructor
  · intro h k _
    exact muchos (h _ (by unfold base; omega)) (h _ (by unfold base; omega))
  intro h
  exact (collatz_bit hp).mpr (fun k hk => tomar (h k hk))

theorem mersenne_bit : PruebaM.Mersenne ↔ ∀ n, 13≤n → FaltaM n → PodaM.Pendiente (A n) →
    unBit (PruebaM.M (A n)) := by
  constructor
  · intro h n hn hf hp
    have hx := h (A n) (by unfold A; omega)
    exact tomar (muchos hx ((mismo_fin (restantes.mp h n hn hf hp)).mp hx))
  intro h
  apply frecuencia_mersenne.mpr
  intro n hn hf hp
  exact (compara_bit (h n hn hf hp)).vuelta

#print axioms preparar_bit
#print axioms muchos
#print axioms compara_bit
#print axioms collatz_bit
#print axioms collatz_progresion
#print axioms mersenne_bit
end FrecuenciaRama
