/- A una misma fecha y un mismo valor, toda la octava comparte
   el peso. El intervalo semiabierto es esencial en la cota estricta. -/
import CuadradoAditivo
namespace PesoLlegada
open Salidas PalabrasExcursion FibraEvento
variable {h i x y z k t : Nat} {f : Nat → Nat}

def Octava (h x : Nat) := 2^h≤x ∧ x<2*2^h

theorem encerrar (u : i≤h) (p : Octava h x) :
    3^cuenta i x*2^h≤2^i*iterar i x ∧ 2^i*iterar i x<3^(cuenta i x+1)*2^h := by
  have a := CapasPrefijos.multiplicador i x
  have b := RetornoExcursion.final i x
  have v := Nat.pow_le_pow_right (by decide : 0<2) u
  refine ⟨Nat.le_trans (Nat.mul_le_mul_left _ p.1) a,?_⟩
  rw [Nat.pow_succ,Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le b (Nat.mul_le_mul_left _ (by have := p.2; omega))

theorem unico (u : i≤h) (p : Octava h x) (q : Octava h z)
    (t : iterar i x=iterar i z) : cuenta i x=cuenta i z := by
  obtain ⟨a,b⟩ := encerrar u p
  obtain ⟨c,d⟩ := encerrar u q
  rw [t] at a b
  have menor {r s : Nat} (v : 3^r*2^h<3^(s+1)*2^h) : r≤s := by
    apply Nat.le_of_not_lt
    intro w
    have := Nat.mul_le_mul_right (2^h) (Nat.pow_le_pow_right (by decide : 0<3)
      (show s+1≤r by omega))
    exact Nat.not_le.mpr v this
  exact Nat.le_antisymm (menor (Nat.lt_of_le_of_lt a d)) (menor (Nat.lt_of_le_of_lt c b))

theorem cantidad (u : i≤h) (p : ∀ j, j<k → Octava h (f j) ∧ iterar i (f j)=y ∧
      2^i*y<3^cuenta i (f j)*(f j+t))
    (d : ∀ a b, a<b → b<k → f a≠f b) : k≤t := by
  by_cases e : k=0
  · omega
  obtain ⟨b,c,_⟩ := p 0 (by omega)
  apply FibraEvento.cantidad (i:=i) (r:=cuenta i (f 0)) (y:=y) _ d
  intro j w
  obtain ⟨a,g,v⟩ := p j w
  have r := unico u a b (g.trans c.symm)
  rw [r] at v
  exact ⟨r,g,v⟩

end PesoLlegada
#print axioms PesoLlegada.encerrar
#print axioms PesoLlegada.unico
#print axioms PesoLlegada.cantidad
