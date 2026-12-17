/- Cada posición i≥1 usa un intervalo diádico distinto. Las posiciones
   de índice cero se colocan al final de la numeración. -/
import TramoTecho
namespace EtiquetasTecho
open Salidas TechoTerminal TramoTecho MinimosTecho

def numero (M a : Nat) : Nat → Nat
  | 0 => 2*M+1+a
  | j+1 => (M+1)/2^j+(a+1)/2^j-1

def Usa (M s z c : Nat) :=
  ∃ a i, Red M s a ∧ 2^(i-1) ∣ a+1 ∧ iterar i a=z ∧ numero M a i=c

variable {M a b i j s t x y z c : Nat}

theorem intervalo (p : a≤M) (q : 2^i ∣ a+1) :
    (M+1)/2^i≤numero M a (i+1) ∧ numero M a (i+1)<2*((M+1)/2^i) := by
  have y := Nat.div_pos (Nat.le_of_dvd (by omega) q) (Nat.pow_pos (by decide))
  have v := Nat.div_le_div_right (c:=2^i) (by omega : a+1≤M+1)
  rw [numero]
  omega

theorem orden (v : i<j) (p : 0<a) (g : a≤M) (w : 2^(i-1) ∣ a+1)
    (h : b≤M) (u : 2^(j-1) ∣ b+1) : numero M b j<numero M a i := by
  cases j with
  | zero => omega
  | succ j =>
    have k := (intervalo h (i:=j) u).2
    cases i with
    | zero =>
      have := Nat.div_le_self (M+1) (2^j)
      change numero M b (j+1)<2*M+1+a
      omega
    | succ i =>
      have y := (intervalo g (i:=i) w).1
      have d := Nat.div_le_div_left (a:=M+1)
        (Nat.pow_le_pow_right (by decide : 0<2) (by omega : i+1≤j)) (Nat.pow_pos (by decide))
      rw [Nat.pow_succ,← Nat.div_div_eq_div_mul] at d
      omega

theorem igual (p : 0<a) (g : a≤M) (w : 2^(i-1) ∣ a+1)
    (r : 0<b) (h : b≤M) (u : 2^(j-1) ∣ b+1)
    (y : numero M a i=numero M b j) : i=j ∧ a=b := by
  rcases Nat.lt_trichotomy i j with d|d|d
  · have := orden d p g w h u; omega
  · subst j
    refine ⟨rfl,?_⟩
    cases i with
    | zero => simp only [numero] at y; omega
    | succ i =>
      change 2^i ∣ a+1 at w
      change 2^i ∣ b+1 at u
      have e := Nat.div_pos (Nat.le_of_dvd (by omega) w) (Nat.pow_pos (by decide))
      have f := Nat.div_pos (Nat.le_of_dvd (by omega) u) (Nat.pow_pos (by decide))
      rw [numero,numero] at y
      have := Nat.zero_le ((M+1)/2^i)
      have k : (a+1)/2^i=(b+1)/2^i := by omega
      have := Nat.mul_div_cancel' w
      rw [k,Nat.mul_div_cancel' u] at this
      omega
  have := orden d r h u g w; omega

theorem tope (h : Usa M s z c) : c<3*M+2 := by
  obtain ⟨a,i,g,p,_,rfl⟩ := h
  have b := (limites g).2.2.2
  cases i with
  | zero => rw [numero]; omega
  | succ i =>
    have := (intervalo b (i:=i) p).2
    have := Nat.div_le_self (M+1) (2^i)
    omega

theorem separa (f : Cerrada M s) (g : Cerrada M t) (h : Usa M s x c)
    (p : Usa M t y c) : s=t ∧ x=y := by
  obtain ⟨a,i,v,b,rfl,rfl⟩ := h
  obtain ⟨a',j,u,d,rfl,e⟩ := p
  obtain ⟨z,l⟩ := (limites v).2.2
  obtain ⟨z',l'⟩ := (limites u).2.2
  obtain ⟨rfl,rfl⟩ := igual z' l' d z l b e
  exact ⟨distinta f g (.unir v (.vuelta u)),rfl⟩

theorem asigna (h : Ficha M s z) : ∃ c, Usa M s z c := by
  obtain ⟨a,i,r,g,p⟩ := h
  exact ⟨_,a,i,r,g,p,rfl⟩

end EtiquetasTecho
#print axioms EtiquetasTecho.igual
#print axioms EtiquetasTecho.tope
#print axioms EtiquetasTecho.separa
