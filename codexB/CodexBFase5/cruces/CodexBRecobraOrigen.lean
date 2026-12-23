import CodexBBandaCorta
import CodexBSeparacionVerificada

/- Codex B · No se necesitan las etiquetas para recuperar el
   origen si se conocen los dos exponentes y la última V. La
   banda identifica incluso el orden entre recorridos distintos. -/
namespace CodexBRecobraOrigen
open Salidas Reinicios CodexBArranque CodexBNudoDeV CodexBDesfaseDiez CodexBSeparacionCorta
open CodexBFichaCorta CodexBListaCorta CodexBBandaCorta CodexBUltimoBrazo
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s x y z u v a b c d l k : ℕ} {R : Regla} {L : List ℕ}

def admite (x u : ℕ) :=
  Padre (x%589824) ∧ entra (x%589824) x ∧ x<u ∧ u<x+techo (x%589824)

def lectura (b h v : ℕ) := 2^b*(v+2)/3^(h+1)

theorem division (b k y : ℕ) : lectura b k (V y)=2^b*(y+1)/3^k := by
  rw [lectura,V,show 3*y+1+2=(y+1)*3 by omega,←mul_assoc,pow_succ,
    Nat.mul_div_mul_right _ _ (by decide : 0<3)]

theorem ventana (p : Banda d k x y l) :
    x<lectura d k (V y) ∧ lectura d k (V y)<x+l := by
  rw [division]
  have h : 0<3^k := by positivity
  constructor
  · exact (Nat.le_div_iff_mul_le h).mpr (by rw [mul_comm];exact p.1.le)
  apply (Nat.div_lt_iff_lt_mul h).mpr
  rw [mul_comm (x+l)]
  exact (Nat.mul_le_mul_left _ (by omega : y+1≤y+10)).trans_lt p.2

theorem aparece (p : En r x) (a : Acepta R) (m : (viaje R s r L).relacion x y) :
    admite x (lectura (viaje R s r L).bits (viaje R s r L).tritos (V y)) := by
  obtain ⟨e,h⟩ := lista a m
  rw [admite,p.2]
  exact ⟨p.1,e,ventana h⟩

theorem distancia (p : En r x) (q : En s y) (g : entra r x) (h : entra s y)
    (t : x<y) : x+techo r≤y+1 := by
  have a := cuatro p
  have b := cuatro q
  by_cases w : x+9≤y
  · rw [techo];split <;> omega
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le t.le
  have z : j=4 ∨ j=8 := by omega
  have v := CodexBDiezCertificado.todas p.1
  rw [apto,decide_eq_true_eq] at v
  have d : s=r+j := by have := p.2;have := q.2;omega
  have l := CodexBSeparacionVerificada.todas p.1
  rw [bien,Bool.and_eq_true] at l
  have f : filtro r j=true := by rcases z with rfl|rfl;exact l.1;exact l.2
  subst s y
  have u := cercano p q f g h
  rw [techo,ite_eq_left u];omega

theorem orden (m : admite x u) (n : admite y v) (g : x<y) : u<v := by
  have h := distancia (x:=x) (y:=y) ⟨m.1,rfl⟩ ⟨n.1,rfl⟩ m.2.1 n.2.1 g
  exact m.2.2.2.trans_le (h.trans n.2.2.1)

theorem unico (m : admite x u) (n : admite y u) : x=y := by
  rcases lt_trichotomy x y with g|g|g
  · exact (lt_irrefl _ (orden m n g)).elim
  · exact g
  exact (lt_irrefl _ (orden n m g)).elim

theorem nueve (m : admite x u) : u≤x+9 ∧ x<u := by
  have a := m.2.2
  rw [techo] at a;split at a <;> omega

theorem parametro (m : admite x u) : x/589824=u/589824 := by
  have g := CodexBDiezCertificado.todas m.1
  rw [apto,decide_eq_true_eq] at g
  have := nueve m
  omega

theorem recupera (p : En r x) (a : Acepta R) (m : (viaje R s r L).relacion x y) :
    ∃! z, admite z (lectura (viaje R s r L).bits (viaje R s r L).tritos (V y)) :=
  ⟨x,aparece p a m,fun _ n=>unico n (aparece p a m)⟩

end CodexBRecobraOrigen
#print axioms CodexBRecobraOrigen.ventana
#print axioms CodexBRecobraOrigen.distancia
#print axioms CodexBRecobraOrigen.orden
#print axioms CodexBRecobraOrigen.nueve
#print axioms CodexBRecobraOrigen.parametro
#print axioms CodexBRecobraOrigen.recupera
