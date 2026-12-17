/- Tramos sin adiciones a ambos lados de la segunda incorporación posible.
   Cada recursión aporta tres pasos ordinarios, dos de ellos pares. -/
import RangoRelativo
namespace TramoComun
open Salidas TerminalesHuella ParesRelativos SalidaTerminal
variable {a b v z n j k t i : Nat}

inductive Quieto (v z : Nat) : Nat → Nat → Nat → Prop where
  | fin : Quieto v z z 0 0
  | mas {a b j k : Nat} : T a=b → a≠v → ¬FechasTerminales.Nueva a →
      Quieto v z b j k → Quieto v z a (j+1) (k+(if a%2=0 then 1 else 0))

theorem datos (q : Quieto v z a j k) :
    iterar j a=z ∧ pares a j=k ∧
      (∀ i, i≤j → ∀ t, Hoja (iterar i a) t → Hoja a t) ∧
      (∀ i, i<j → iterar i a≠v) := by
  induction q with
  | fin => exact ⟨rfl,rfl,fun i u => by rw [show i=0 by omega]; exact fun _ p => p,
      fun i v => by omega⟩
  | @mas a b j k e g h _ ih =>
    rw [abrir,pares,e]
    refine ⟨ih.1,by rw [ih.2.1],?_,?_⟩
    · rintro (_|i) p t w
      · exact w
      rw [abrir,e] at w
      exact Classical.byContradiction fun v => h ⟨t,e.symm ▸ ih.2.2.1 i (by omega) t w,v⟩
    rintro (_|i) p
    · exact g
    rw [abrir,e]
    exact ih.2.2.2 i (by omega)

theorem par (q : Quieto v z b j k) (e : a=2*b) (g : 0<a) (h : a≠v) :
    Quieto v z a (j+1) (k+1) := by
  have c : a%2=0 := by omega
  simpa only [if_pos c] using Quieto.mas (Salidas.paso (x:=a) b (by omega)) h
    (FechasTerminales.par g c) q

theorem impar (q : Quieto v z b j k) (e : 3*a+1=2*b) (g : a%4=1) (h : a≠v) :
    Quieto v z a (j+1) k := by
  simpa only [if_neg (show a%2≠0 by omega),Nat.add_zero] using
    Quieto.mas (Salidas.paso (x:=a) b (by omega)) h (FechasTerminales.unoCuatro g) q

theorem base (n : Nat) : Quieto (27*n+20) (18*n+13) (24*n+17) 2 1 :=
  impar (b:=36*n+26) (par .fin (by omega) (by omega) (by omega))
    (by omega) (by omega) (by omega)

theorem alta (n : Nat) : Quieto (27*n+20) (27*n+20) (72*n+53) 3 2 :=
  impar (b:=108*n+80) (par (b:=54*n+40) (par .fin (by omega) (by omega) (by omega))
    (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)

def pivote (n u : Nat) := if u=0 then 24*n+17 else 48*n+35

def Clase (n d u : Nat) :=
  u≤1 ∧ (n%3=0 → d=0) ∧ (n%3=1 → u=1) ∧ (n%3=2 → u=0)

theorem tramo (r : Reduce a n) (g : a%3≠0) :
    24*n+17≤T a ∧ (n%3=0 → a%3=2) ∧ ∃ d u, Clase n d u ∧ Quieto (27*n+20) (pivote n u) (T a) (3*d) (2*d) := by
  induction r with
  | once n =>
    rw [Salidas.paso (x:=16*n+11) (24*n+17) (by omega)]
    exact ⟨by omega,by omega,0,0,by unfold Clase; omega,.fin⟩
  | veintitres n =>
    rw [Salidas.paso (x:=32*n+23) (48*n+35) (by omega)]
    exact ⟨by omega,by omega,0,1,by unfold Clase; omega,.fin⟩
  | @tres k n _ ih =>
    obtain ⟨g,a0,d,u,h,q⟩ := ih (by omega)
    rw [Salidas.paso (x:=6*k+1) (9*k+2) (by omega)] at g q
    rw [Salidas.paso (x:=16*k+3) (24*k+5) (by omega)]
    refine ⟨by omega,by omega,d+1,u,by unfold Clase at h ⊢; omega,?_⟩
    rw [show 3*(d+1)=3*d+1+1+1 by omega,show 2*(d+1)=2*d+1+1 by omega]
    exact impar (b:=36*k+8) (par (b:=18*k+4) (par q (by omega) (by omega) (by omega))
      (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)

theorem puente (n : Nat) :
    Hoja (72*n+53) t ↔ Hoja (48*n+35) t ∨ Hoja (27*n+20) t := by
  have g := FechasTerminales.tercera (3*n+2) (s:=t)
  rw [show 16*(3*n+2)+3=48*n+35 by omega,show 6*(3*n+2)+1=18*n+13 by omega,
    Salidas.paso (x:=48*n+35) (72*n+53) (by omega),
    Salidas.paso (x:=18*n+13) (27*n+20) (by omega)] at g
  exact g

end TramoComun
#print axioms TramoComun.datos
#print axioms TramoComun.tramo
#print axioms TramoComun.puente
