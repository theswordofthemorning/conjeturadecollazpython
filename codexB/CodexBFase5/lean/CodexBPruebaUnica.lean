import CodexBVentanaImpar
import CodexBSubidaPar

/- Codex B · Una sola comparación finita basta para todos los largos
   de una racha impar y todos los levantamientos del destino. -/
namespace CodexBPruebaUnica
open Salidas Reinicios PrecioCamino PrecioInverso CodexBReservaPrecio CodexBVentanaImpar
variable {y z x i d s a b v : ℕ}

def falta (d s y : ℕ) := 3^s*minimo d y-minimo (d+s) (iterar s y)

theorem peso_lleno (p : 2^s∣y+1) : peso s y=s := by
  obtain ⟨v,k⟩ := p
  have f : 0<v := by
    by_contra! a
    rw [show v=0 by omega,mul_zero] at k
    omega
  have g := (CodexBMaximo.todos_impares s v f).2
  rwa [show 2^s*v-1=y by omega] at g

theorem sin_perdida : falta d s y=0 ↔ minimo (d+s) (iterar s y)=3^s*minimo d y := by
  have u := prolongar d s y
  have a := Nat.mul_le_mul_right (minimo d y)
    (Nat.pow_le_pow_right (show 0<3 by decide) (Cota.tope s y))
  unfold falta
  omega

theorem escala (p : 2^s∣y+1) (u : i≤s) (l : 2*d≤i) :
    minimo (d+s) (iterar s y)=3^(s-i)*minimo (d+i) (iterar i y) := by
  obtain ⟨z,f,t⟩ := logrado (d+s) (iterar s y)
  have a := peso_lleno p
  have g := antes p (show Gana d s y z from ⟨f,t.symm⟩) l u
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le u
  have b := peso_lleno (dvd_trans (pow_dvd_pow 2 u) p)
  subst s
  rw [Cota.sumaPeso,b] at a
  rw [t,←add_assoc,ultimo,g.1,g.2,Nat.add_sub_cancel_left,Nat.add_left_cancel a]

theorem largamente (p : 2^s∣y+1) (u : i≤s) (l : 2*d≤i) :
    falta d s y=3^(s-i)*falta d i y := by
  unfold falta
  rw [escala p u l,Nat.mul_sub,←mul_assoc,←pow_add,Nat.sub_add_cancel u]

theorem prefijo (p : falta d s y=0) (u : i≤s) : falta d i y=0 := by
  rw [sin_perdida] at p ⊢
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le u
  have c := prolongar (d+i) k (iterar i y)
  rw [add_assoc,←sumar,p] at c
  have m := Nat.mul_le_mul_right (minimo (d+i) (iterar i y))
    (Nat.pow_le_pow_right (show 0<3 by decide) (Cota.tope k (iterar i y)))
  have e := c.trans m
  rw [pow_add,mul_comm (3^i),mul_assoc] at e
  exact le_antisymm ((prolongar d i y).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Cota.tope i y))))
      (Nat.le_of_mul_le_mul_left e (by positivity))

theorem conserva_diferencia (p : 2^s∣y+1) (d v : ℕ) :
    falta d s (y+2^s*3^d*v)=falta d s y := by
  have e : iterar s (y+2^s*3^d*v)=iterar s y+3^(d+s)*v := by
    rw [mul_assoc,(alzar _ _ _).1,peso_lleno p,pow_add]
    ring
  unfold falta
  rw [e,traslada,show 2^s*3^d*v=3^d*(2^s*v) by ring,traslada,mul_add]
  rw [show 3^s*(2^d*(3^d*(2^s*v)))=2^(d+s)*(3^(d+s)*v) by
    rw [pow_add,pow_add];ring]
  exact Nat.add_sub_add_right _ _ _

theorem cambia (p : 2^s∣y+3^d*a+1) (q : 2^s∣y+3^d*b+1) :
    falta d s (y+3^d*a)=falta d s (y+3^d*b) := by
  have aux (A B : ℕ) (h : A≤B) (g : 2^s∣y+3^d*A+1) (k : 2^s∣y+3^d*B+1) :
      falta d s (y+3^d*A)=falta d s (y+3^d*B) := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [mul_add,←add_assoc,add_right_comm] at k
    have u := (Nat.dvd_add_iff_right g).mpr k
    obtain ⟨v,rfl⟩ := (Nat.Coprime.pow s d (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left u
    rw [show y+3^d*(A+2^s*v)=y+3^d*A+2^s*3^d*v by ring,conserva_diferencia g]
  rcases le_total a b with m|m
  · exact aux _ _ m p q
  exact (aux _ _ m q p).symm

theorem una (y d : ℕ) : ∃ a, 2^(2*d)∣y+3^d*a+1 ∧
    (falta d (2*d) (y+3^d*a)=0 ↔
      ∀ s v, 2^s∣y+3^d*v+1 → falta d s (y+3^d*v)=0) := by
  obtain ⟨a,h⟩ := CodexBSubidaPar.resuelve
    (Nat.Coprime.pow d (2*d) (by decide : Nat.Coprime 3 2)) (by positivity) (y+1)
  rw [add_right_comm] at h
  refine ⟨a,h,⟨?_,fun t=>t _ _ h⟩⟩
  intro f s v p
  rcases le_total s (2*d) with u|u
  · rw [cambia p (dvd_trans (pow_dvd_pow 2 u) h)]
    exact prefijo f u
  rw [largamente p u le_rfl,cambia (dvd_trans (pow_dvd_pow 2 u) p) h,f,mul_zero]

end CodexBPruebaUnica

#print axioms CodexBPruebaUnica.escala
#print axioms CodexBPruebaUnica.largamente
#print axioms CodexBPruebaUnica.cambia
#print axioms CodexBPruebaUnica.una
