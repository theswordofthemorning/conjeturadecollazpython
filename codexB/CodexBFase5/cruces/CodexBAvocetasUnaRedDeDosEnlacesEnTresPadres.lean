import CodexBAvocetasElArbolInversoCompruebaLosDosRelojes

/- Codex B · R2089 · Avocetas. Dos enlaces cortos que pasan por un mayor dan una reunión con un menor fuera del cuadrado. El certificado conserva los tres padres. -/
namespace CodexBAvocetasUnaRedDeDosEnlacesEnTresPadres
open Salidas (iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Dentro)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo (periodo)
open CodexBAvocetasElArbolInversoCompruebaLosDosRelojes (cuadro repite)

variable {H d k e f x w y A W Y : ℕ}

def Enlace (x A d y Y k : ℕ) :=
  2^d ∣ A ∧ 2^k ∣ Y ∧ iterar d x=iterar k y ∧
  3^peso d x*(A/2^d)=3^peso k y*(Y/2^k)

theorem recta (l : 2^d ∣ A) (x t : ℕ) :
    iterar d (x+A*t)=iterar d x+3^peso d x*(A/2^d)*t := by
  have a := (alzar d x (A/2^d*t)).1
  rw [← Nat.mul_assoc, Nat.mul_div_cancel' l, ← Nat.mul_assoc] at a
  exact a

theorem une (l : Enlace x A d y Y k) (t : ℕ) :
    iterar d (x+A*t)=iterar k (y+Y*t) := by
  rw [recta l.1,recta l.2.1,l.2.2.1,l.2.2.2]

theorem compone (u : iterar d x=iterar k w) (v : iterar e w=iterar f y) :
    iterar (d+e) x=iterar (f+k) y := by
  rw [sumar,sumar,u,v.symm,← sumar,← sumar,Nat.add_comm k e]

def Tres (H x w y d k e f A W Y : ℕ) :=
  d≤H ∧ k≤H ∧ e≤H ∧ f≤H ∧ 0<y ∧ y<x ∧ x<w ∧ 0<Y ∧ Y≤A ∧ A≤W ∧
  589824 ∣ A ∧ 589824 ∣ W ∧ 589824 ∣ Y ∧
  Enlace x A d w W k ∧ Enlace w W e y Y f ∧
  periodo H H ∣ A ∧ borde H<x ∧ cuadro x H=false

def Ventaja (H x w y d k e f : ℕ) :=
  d≤H ∧ k≤H ∧ e≤H ∧ f≤H ∧ 0<y ∧ y<x ∧ x<w ∧
  iterar d x=iterar k w ∧ iterar e w=iterar f y ∧
  ¬Dentro x H H ∧ Dentro x (2*H) (2*H)

theorem padre (l : 589824 ∣ A) (x t : ℕ) : (x+A*t)%589824=x%589824 := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left l t),
      Nat.add_zero, Nat.mod_mod]

theorem persiste (l : Tres H x w y d k e f A W Y) (t : ℕ) :
    0<Y ∧ 0<A ∧ 0<W ∧ (x+A*t)%589824=x%589824 ∧
    (w+W*t)%589824=w%589824 ∧ (y+Y*t)%589824=y%589824 ∧
    Ventaja H (x+A*t) (w+W*t) (y+Y*t) d k e f := by
  obtain ⟨a,b,c,g,r,s,p,q,u,v,i,j,o,l₁,l₂,l₃,l₄,l₅⟩ := l
  have U := Nat.mul_le_mul_right t u
  have V := Nat.mul_le_mul_right t v
  have m := une l₁ t
  have n := une l₂ t
  refine ⟨q,by omega,by omega,padre i x t,padre j w t,padre o y t,
    a,b,c,g,by omega,by omega,by omega,m,n,?_,d+e,by omega,f+k,by omega,
    y+Y*t,by omega,(compone m n).symm⟩
  obtain ⟨z,h⟩ := l₃
  rw [h,Nat.mul_assoc]
  exact repite l₄ l₅ _

end CodexBAvocetasUnaRedDeDosEnlacesEnTresPadres
#print axioms CodexBAvocetasUnaRedDeDosEnlacesEnTresPadres.recta
#print axioms CodexBAvocetasUnaRedDeDosEnlacesEnTresPadres.une
#print axioms CodexBAvocetasUnaRedDeDosEnlacesEnTresPadres.compone
#print axioms CodexBAvocetasUnaRedDeDosEnlacesEnTresPadres.padre
#print axioms CodexBAvocetasUnaRedDeDosEnlacesEnTresPadres.persiste
