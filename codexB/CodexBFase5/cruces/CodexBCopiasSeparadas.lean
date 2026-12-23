import CodexBCuartoPiso

/- Codex B · Cada copia conserva el orden. Los plazos distintos dan
   conjuntos disjuntos. La imagen de una subfamilia a Q-2 tritos se
   describe por una progresión exacta, desde su primer elemento. -/
namespace CodexBCopiasSeparadas
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBCopiaSimultanea
open CodexBUnImparEnFechaFija (inclina unica)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {a b h L M w v x i j : ℕ}
set_option maxHeartbeats 1350000

theorem orden (c : apto a b h L) (p : viajero w) (q : viajero v)
    (l : w<v) : copia a b h L w<copia a b h L v := by
  obtain ⟨i,r,f⟩ := ajusta c p
  obtain ⟨j,s,g⟩ := ajusta c q
  have h₁ := (impar p).1
  have h₂ := (impar q).1
  have m := Nat.mul_le_mul_left (2^L) (show T w+1≤T v by omega)
  rw [Nat.mul_succ] at m
  have t : 2^j<2^L := Nat.pow_lt_pow_right (by decide) (s.trans_le c.1)
  have e : indice a b h L w < indice a b h L v := by
    by_contra! z
    have := Nat.mul_le_mul_left (3^(Q a b h)) z
    have y := (Nat.le_add_right _ (2^i)).trans f.le
    clear h₁ h₂ f l
    omega
  unfold copia alza
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left e (by positivity)) (by decide)) _

theorem separa (f : iterar i x=T w) (p : viajero w)
    (g : peso j x=peso i x) : j ≤ i := by
  by_contra! l
  obtain ⟨n,t⟩ := Nat.exists_eq_add_of_le l
  rw [show j = i+(n+1) by omega,Cota.sumaPeso,f,peso,(impar p).2.1] at g
  omega

theorem inyecta (c : apto a b h L) (d : apto a b h M)
    (p : viajero w) (q : viajero v)
    (e : copia a b h L w=copia a b h M v) : L=M ∧ w=v := by
  obtain ⟨f,r⟩ := sincroniza c p
  obtain ⟨g,s⟩ := sincroniza d q
  rw [e] at f r
  have t := separa f p (s.trans r.symm)
  have u := separa g q (r.trans s.symm)
  have l : L=M := by omega
  subst M
  have := (impar p).1
  have := (impar q).1
  exact ⟨rfl,by omega⟩

theorem mueve (p : viajero w) (u : ℕ) : viajero (w+2^16*3^(Q a b h)*u) := by
  rw [show 2^16*3^(Q a b h)*u=589824*(3^(peso (D b) a+h)*u) by
    unfold Q;rw [←Nat.add_assoc,pow_add];ring]
  unfold viajero
  rw [Nat.add_mul_mod_self_left]
  exact p

theorem rectas (c : apto a b h L) (p : viajero w) (u : ℕ) :
    copia a b h L (w+2^16*3^(Q a b h)*u)=
      copia a b h L w+589824*(2^(b+L+15)*3^h*u) := by
  have g := ajusta c (mueve (a:=a) (b:=b) (h:=h) p u)
  have e : T (w+2^16*3^(Q a b h)*u)=T w+3^(Q a b h+1)*(2^15*u) := by
    have t := (impar (mueve (a:=a) (b:=b) (h:=h) p u)).1
    have v := (impar p).1
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    rw [t,pow_succ,mul_add 2 (T w),v]
    ring
  unfold tramo at g
  rw [e] at g
  have f := unica g (inclina (ajusta c p) (2^15*u))
  unfold copia alza
  rw [f,pow_add,pow_add]
  ring

end CodexBCopiasSeparadas
#print axioms CodexBCopiasSeparadas.orden
#print axioms CodexBCopiasSeparadas.separa
#print axioms CodexBCopiasSeparadas.inyecta
#print axioms CodexBCopiasSeparadas.mueve
#print axioms CodexBCopiasSeparadas.rectas
