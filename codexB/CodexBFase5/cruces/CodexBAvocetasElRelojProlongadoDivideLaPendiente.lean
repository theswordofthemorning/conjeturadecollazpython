import CodexBAvocetasUnIntervaloPorPesoYLongitudParaElMapaEntero

/- Codex B · R2100 · Avocetas. Una identidad afín con cualquiera de las fechas propias hasta J obliga a una pendiente divisible por dos elevado al reloj prolongado del socio. -/
namespace CodexBAvocetasElRelojProlongadoDivideLaPendiente
open Salidas (iterar sumar)
open Reinicios (peso alzar)

def modulo (J U : ℕ) := 2^J*3^U

def Unica (x J U : ℕ) :=
  ∃d≤J,∃k y B,∀t : ℕ,0<y+B*t ∧ y+B*t<x+modulo J U*t ∧
    iterar k (y+B*t)=iterar d (x+modulo J U*t)

def Fija (x J U k y B : ℕ) :=
  ∀t : ℕ,0<y+B*t ∧ y+B*t<x+modulo J U*t ∧
    iterar k (y+B*t)=iterar J (x+modulo J U*t)

variable {x J U k y B : ℕ}

theorem al_final : Unica x J U ↔ ∃k y B,Fija x J U k y B := by
  constructor
  · rintro ⟨d,l,k,y,B,g⟩
    refine ⟨k+(J-d),y,B,fun t=>?_⟩
    obtain ⟨p,r,a⟩ := g t
    exact ⟨p,r,by rw [sumar,a,← sumar,Nat.add_sub_of_le l]⟩
  rintro ⟨k,y,B,g⟩
  exact ⟨J,le_rfl,k,y,B,g⟩

theorem topes (g : Fija x J U k y B) :
    0<y ∧ y<x ∧ iterar k y=iterar J x ∧ B≤modulo J U := by
  have q := g 0
  simp only [mul_zero,add_zero] at q
  refine ⟨q.1,q.2.1,q.2.2,?_⟩
  by_contra! a
  have z := Nat.mul_le_mul_right x (show modulo J U+1≤B from a)
  rw [Nat.add_mul,one_mul] at z
  have r := (g x).2.1
  omega

theorem coeficiente (g : Fija x J U k y B) :
    3^peso k y*B=3^(peso J x+U)*2^k := by
  have e := (g (2^k)).2.2
  rw [Nat.mul_comm B,modulo,Nat.mul_assoc (2^J),(alzar ..).1,(alzar ..).1,
    (topes g).2.2.1,← Nat.mul_assoc (3^peso J x),← pow_add] at e
  exact Nat.add_left_cancel e

theorem paso (g : Fija x J U k y B) :
    ∃c,0<c ∧ B=2^k*c ∧ 3^peso k y*c=3^(peso J x+U) := by
  have h := coeficiente g
  obtain ⟨c,e⟩ := (Nat.Coprime.pow k (peso k y) (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left
    (show 2^k ∣ 3^peso k y*B by rw [h]; exact dvd_mul_left ..)
  rw [e,Nat.mul_comm (2^k),← Nat.mul_assoc] at h
  have z := Nat.eq_of_mul_eq_mul_right (by positivity : 0<2^k) h
  have p : 0<c := by
    have a : 0<3^peso k y*c := z.symm ▸ (by positivity : 0<3^(peso J x+U))
    exact Nat.pos_of_mul_pos_left a
  exact ⟨c,p,e,z⟩

end CodexBAvocetasElRelojProlongadoDivideLaPendiente
#print axioms CodexBAvocetasElRelojProlongadoDivideLaPendiente.al_final
#print axioms CodexBAvocetasElRelojProlongadoDivideLaPendiente.topes
#print axioms CodexBAvocetasElRelojProlongadoDivideLaPendiente.coeficiente
#print axioms CodexBAvocetasElRelojProlongadoDivideLaPendiente.paso
