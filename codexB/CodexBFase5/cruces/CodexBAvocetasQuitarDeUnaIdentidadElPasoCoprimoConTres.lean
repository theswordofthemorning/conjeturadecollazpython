import CodexBAvocetasTreceVecinosParaDescartarElPrecio

/- Codex B · R2136 · Avocetas. Al refinar el índice, sólo influye
la potencia de tres de su paso. Con relojes fijos y socio afín,
se puede suprimir todo factor coprimo con tres. -/
namespace CodexBAvocetasQuitarDeUnaIdentidadElPasoCoprimoConTres
open Salidas (iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)

def Subregla (x J U a : ℕ) :=
  ∃d≤J,∃k y B,∀t : ℕ,0<y+B*t ∧ y+B*t<x+modulo J U*a*t ∧
    iterar k (y+B*t)=iterar d (x+modulo J U*a*t)

variable {x J U a k y B : ℕ}

theorem fuerza (e : ∀t : ℕ,iterar k (y+B*t)=iterar J (x+modulo J U*a*t)) :
    3^peso k y*B=3^(peso J x+U)*2^k*a := by
  have r : iterar k y=iterar J x := by simpa using e 0
  have h := e (2^k)
  rw [Nat.mul_comm B,modulo,Nat.mul_assoc (2^J),Nat.mul_assoc (2^J),
      (alzar ..).1,(alzar ..).1,r] at h
  rw [Nat.add_left_cancel h,pow_add]
  ring

theorem quita (p : 0<a) (h : Nat.Coprime 3 a) (f : Subregla x J U a) :
    Unica x J U := by
  obtain ⟨d,l,g,u,b,t⟩ := f
  let s := g+(J-d)
  have z (i : ℕ) : iterar s (u+b*i)=iterar J (x+modulo J U*a*i) := by
    unfold s
    rw [sumar,(t i).2.2,←sumar,Nat.add_sub_of_le l]
  have v := fuerza z
  obtain ⟨b',r⟩ := h.symm.pow_right (peso s u) |>.dvd_of_dvd_mul_left
    (show a ∣ 3^peso s u*b by rw [v];exact dvd_mul_left _ _)
  rw [r,Nat.mul_comm a b',←Nat.mul_assoc] at v
  have f₁ := Nat.eq_of_mul_eq_mul_right p v
  obtain ⟨m,mul⟩ := (Nat.Coprime.pow s (peso s u) (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left
    (show 2^s ∣ 3^peso s u*b' by rw [f₁];exact dvd_mul_left _ _)
  have f₂ : 3^peso s u*m=3^(peso J x+U) := by
    rw [mul,Nat.mul_comm (2^s),←Nat.mul_assoc] at f₁
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0<2^s) f₁
  have a₀ : 0<u ∧ u<x ∧ iterar s u=iterar J x := by
    simpa using And.intro (t 0).1 (And.intro (t 0).2.1 (z 0))
  have a₁ : b≤modulo J U*a := by
    by_contra! w
    have q := Nat.mul_le_mul_right x (show modulo J U*a+1≤b from w)
    rw [Nat.add_mul,one_mul] at q
    have j := (t x).2.1
    omega
  have a₂ : b'≤modulo J U := by
    rw [r,Nat.mul_comm a b'] at a₁
    exact Nat.le_of_mul_le_mul_right a₁ p
  refine ⟨J,le_rfl,s,u,b',fun i=>⟨by omega,Nat.add_lt_add_of_lt_of_le a₀.2.1
      (Nat.mul_le_mul_right i a₂),?_⟩⟩
  rw [mul,modulo,mul_assoc,mul_assoc (2^J),(alzar ..).1,(alzar ..).1,
      a₀.2.2,←mul_assoc (3^peso s u),f₂,pow_add,mul_assoc]

end CodexBAvocetasQuitarDeUnaIdentidadElPasoCoprimoConTres
#print axioms CodexBAvocetasQuitarDeUnaIdentidadElPasoCoprimoConTres.fuerza
#print axioms CodexBAvocetasQuitarDeUnaIdentidadElPasoCoprimoConTres.quita
