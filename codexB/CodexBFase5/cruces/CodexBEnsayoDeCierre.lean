import CodexBConstanteDeLaVuelta

/- Codex B · Plantear primero el cierre. En un bloque cerrado en
   el mapa, la integridad del candidato fuerza el dibujo completo.
   No hace falta volver a ejecutar sus aristas. -/
namespace CodexBEnsayoDeCierre
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue punta)
open CodexBResiduoDeLaUve (M inyectiva)
open CodexBRelojDeMarcas (reloj cotas)
open CodexBTramosDeUves (Trazo total)
open CodexBVueltaDeUves (Vueltas una)
open CodexBConstanteDeLaVuelta
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w x y z d i L P : ℕ}
set_option maxHeartbeats 1450000

def Pasa (w d : ℕ) := 3^total w d<2^reloj w d ∧ 0<total w d ∧ saldo w d∣B w d
def Cierra (w d y : ℕ) := viajero y ∧ Trazo w y d ∧ sigue^[d] y=y

theorem coprimo (l : 0<L) (r : 0<P) (g : 3^P<2^L) :
    Nat.Coprime (M*2^L) (2^L-3^P) := by
  have c := (show Nat.Coprime 2 3 by decide).pow L P
  have a := (Nat.coprime_self_sub_right g.le).mpr c
  have b := (Nat.coprime_sub_self_right g.le).mpr c.symm
  have u := (Nat.coprime_pow_left_iff l _ _).mp a
  have v := (Nat.coprime_pow_left_iff r _ _).mp b
  rw [M,show (589824:ℕ)=2^16*3^2 by decide]
  exact ((v.pow_left _).mul_left ((u.pow_left _).mul_left (v.pow_left _))).mul_left a

theorem automatico (p : viajero w) (l : 0<d) (a : Vueltas w d 0)
    (g : 3^total w d<2^reloj w d) (r : 0<total w d) (e : B w d=saldo w d*z) :
    punta w ≡ z [MOD M*2^reloj w d] := by
  have h : punta w ≡ punta (sigue^[d] w) [MOD M] := una.mp a
  have t := h.mul_left' (2^reloj w d)
  rw [mul_comm _ M,valor p d,e] at t
  have f : 2^reloj w d*punta w=3^total w d*punta w+saldo w d*punta w := by
    rw [←add_mul,saldo,Nat.add_sub_of_le g.le]
  rw [f] at t
  exact Nat.ModEq.cancel_left_of_coprime (coprimo (l.trans_le (cotas p d).1) r g)
    (Nat.ModEq.add_left_cancel' _ t)

theorem construye (p : viajero w) (l : 0<d) (a : Vueltas w d 0)
    (g : 3^total w d<2^reloj w d) (r : 0<total w d) (e : B w d=saldo w d*z) :
    ∃ y, Cierra w d y ∧ punta y=z := by
  obtain ⟨y,⟨q,h,f⟩,_⟩ := CodexBBajarUnaUve.todos p (automatico p l a g r e)
  have t := traslada p q h
  rw [e,←f,←add_mul,saldo,Nat.add_sub_of_le g.le] at t
  exact ⟨y,⟨q,h,inyectiva (CodexBRedFuncional.mantiene q d).1 q
    (Nat.mul_left_cancel (by positivity) t)⟩,f⟩

theorem unica (p : viajero w) (l : 0<d) (h : Cierra w d y) :
    punta y=B w d/saldo w d := by
  obtain ⟨g,_,e⟩ := necesaria p h.1 l h.2.1 h.2.2
  have f : 0<saldo w d := Nat.sub_pos_of_lt g
  rw [e,Nat.mul_div_cancel_left _ f]

theorem criterio (p : viajero w) (l : 0<d) (a : Vueltas w d 0) :
    Pasa w d ↔ ∃! y, Cierra w d y := by
  constructor
  · rintro ⟨g,r,z,e⟩
    obtain ⟨y,h,_⟩ := construye p l a g r e
    exact ⟨y,h,fun x b=>inyectiva b.1 h.1 ((unica p l b).trans (unica p l h).symm)⟩
  rintro ⟨y,h,_⟩
  obtain ⟨g,r,e⟩ := necesaria p h.1 l h.2.1 h.2.2
  exact ⟨g,r,_,e⟩

theorem indefinido (p : viajero w) (l : 0<d) (a : Vueltas w d 0) :
    Pasa w d ↔ ∃! y, viajero y ∧ Trazo w y d ∧ ∀ n, Vueltas y d n := by
  rw [criterio p l a]
  have h : Cierra w d=(fun y=>viajero y ∧ Trazo w y d ∧ ∀ n, Vueltas y d n) := by
    funext y
    apply propext
    exact ⟨fun b=>⟨b.1,b.2.1,(CodexBLimiteDelBucle.infinito b.1 l).mpr b.2.2⟩,
      fun b=>⟨b.1,b.2.1,(CodexBLimiteDelBucle.infinito b.1 l).mp b.2.2⟩⟩
  rw [h]

end CodexBEnsayoDeCierre
#print axioms CodexBEnsayoDeCierre.coprimo
#print axioms CodexBEnsayoDeCierre.automatico
#print axioms CodexBEnsayoDeCierre.construye
#print axioms CodexBEnsayoDeCierre.unica
#print axioms CodexBEnsayoDeCierre.criterio
#print axioms CodexBEnsayoDeCierre.indefinido
