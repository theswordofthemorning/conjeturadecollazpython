import CodexBReservaPrecio
import CodexBRegreso
import CodexBSubidaPar

/- Codex B · Dos ganadores distintos de un mismo mínimo. La coincidencia
   persiste todo el tiempo que se pida al levantar la progresión. -/
namespace CodexBDoblePrecio
open Salidas Reinicios PrecioCamino PrecioInverso CodexBReservaPrecio
open CodexBRecorrido CodexBRegreso CodexBFila
variable {a b v s d i x y : ℕ}

def origen (v : ℕ) := 8361+2^16*(3^6*v)
def destino (v : ℕ) := 7535+3^16*v

theorem base : PrecioInverso.minimo 16 7535=493708689 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem finita : ∀ e : Fin 6, ∀ q : Fin (2^e.val),
    3^e.val*493708689≤PrecioInverso.minimo 16 (3^e.val*7536-(q.val+1)) := by
  decide +kernel

theorem reserva : Reserva 16 7535 := by
  intro e z h
  unfold RelojPar.banda at h
  change 3^e*7536≤z+2^e ∧ z<3^e*7536 at h
  rw [base]
  by_cases p : e<6
  · have g := finita ⟨e,p⟩ ⟨3^e*7536-z-1,by dsimp;omega⟩
    dsimp only at g
    rwa [show 3^e*7536-(3^e*7536-z-1+1)=z by omega] at g
  obtain ⟨y,r,t⟩ := logrado 16 z
  have w := CodexBMaximo.techo 16 y
  rw [r,←t] at w
  have k : 3^6≤3^e := Nat.pow_le_pow_right (by decide) (by omega)
  have b : 2^e≤3^e := Nat.pow_le_pow_left (by decide) _
  omega

theorem precios (v : ℕ) : iterar 16 (origen v)=destino v ∧
    iterar 16 (3*origen v)=destino v ∧
    bruto 16 (origen v)=PrecioInverso.minimo 16 (destino v) ∧
    bruto 16 (3*origen v)=PrecioInverso.minimo 16 (destino v) := by
  have e : 3*origen v=25083+2^16*(3^7*v) := by unfold origen;ring
  rw [e]
  unfold origen destino bruto
  rw [(alzar 16 _ _).1,(alzar 16 _ _).1,(alzar 16 _ _).2,(alzar 16 _ _).2,
      traslada,base,show iterar 16 8361=7535 by decide +kernel,
      show iterar 16 25083=7535 by decide +kernel,
      show peso 16 8361=10 by decide +kernel,show peso 16 25083=9 by decide +kernel]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem vertice (v : ℕ) : iterar 15 (origen v)=2*destino v ∧
    3*iterar 15 (3*origen v)+1=2*destino v := by
  have e : 3*origen v=25083+2^15*(2*3^7*v) := by unfold origen;ring
  have t : origen v=8361+2^15*(2*3^6*v) := by unfold origen;ring
  rw [e,t,(alzar 15 _ _).1,(alzar 15 _ _).1,show iterar 15 8361=15070 by decide +kernel,
      show iterar 15 25083=5023 by decide +kernel,show peso 15 8361=10 by decide +kernel,
      show peso 15 25083=8 by decide +kernel]
  unfold destino
  exact ⟨by ring,by ring⟩

theorem opuestos (v : ℕ) : Admite (origen v) ∧ Admite (3*origen v) ∧
    L (origen v)=origen v ∧ 3*origen v<L (3*origen v) := by
  have p : Admite (origen v) := by unfold Admite origen;omega
  have q : Admite (3*origen v) := by unfold Admite origen;omega
  refine ⟨p,q,?_,?_⟩
  · have g : CodexBCima.cima (origen v)=T (origen v) := by
      apply CodexBCima.fin_unico (CodexBCima.correcta _).1
        (.mas p.1 (.aqui _)) (CodexBCima.correcta _).2
      unfold T origen
      split <;> omega
    obtain ⟨n,h,f⟩ := CodexBFranjas.nacimiento p (by unfold origen;omega)
    have e : CodexBCima.fila (origen v)=n := by
      unfold CodexBCima.fila
      rw [g]
      unfold T
      split <;> omega
    rw [CodexBRecorrido.aplica p,e]
    exact (CodexBFinito.aplica h.1).mpr h
  have t : 3*origen v+5=8*(3136+2^13*3^7*v) := by unfold origen;ring
  obtain ⟨_,_,_,_,_,c⟩ := dos_impares t
  rw [inmediato q c (by omega)]
  omega

theorem empate (h : 2^s∣destino v+1) :
    let Gana := fun x=>iterar (16+s) x=iterar s (destino v) ∧
                       bruto (16+s) x=PrecioInverso.minimo (16+s) (iterar s (destino v))
    Gana (origen v) ∧ Gana (3*origen v) := by
  obtain ⟨r,t,u,w⟩ := precios v
  have g : Reserva 16 (destino v) := amplia (by decide) reserva v
  exact ⟨ganadora g h r u,ganadora g h t w⟩

theorem largo (s : ℕ) : ∃ v, ∀ j, 2^s ∣ destino (v+2^s*j)+1 := by
  obtain ⟨v,h⟩ := CodexBSubidaPar.resuelve
    (Nat.Coprime.pow 16 s (by decide : Nat.Coprime 3 2)) (by positivity) 7536
  refine ⟨v,?_⟩
  intro j
  rw [show destino (v+2^s*j)+1=7536+3^16*v+2^s*(3^16*j) by unfold destino;ring]
  exact Nat.dvd_add h (Nat.dvd_mul_right _ _)

end CodexBDoblePrecio

#print axioms CodexBDoblePrecio.reserva
#print axioms CodexBDoblePrecio.precios
#print axioms CodexBDoblePrecio.vertice
#print axioms CodexBDoblePrecio.opuestos
#print axioms CodexBDoblePrecio.empate
#print axioms CodexBDoblePrecio.largo
