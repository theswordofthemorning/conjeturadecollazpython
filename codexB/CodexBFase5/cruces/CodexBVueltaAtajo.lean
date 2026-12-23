import CodexBMargenMinimo
import CodexBCotaCiclo
import CodexBImparesDistintos

/- Codex B · Traslado al atajo T de una vuelta clásica, incluso cuando
   el punto de partida en el ciclo es el doble de un impar. -/
namespace CodexBVueltaAtajo
open Salidas Reinicios Hienas CodexBTrazo CodexBEntrada CodexBRelojCiclico
open CodexBEncuentroReloj CodexBDensidadGao Function
variable {z y i h w s : ℕ}

def Vuelta (z h w : ℕ) := 0<h ∧ ∃ r, Trazo h w (iterar r z) (iterar r z)

theorem repeticion (t : Repite z) : ∃ s, 0<largo z s := by
  obtain ⟨d,k,e⟩ := t
  let y := iterar d z
  have v : IsPeriodicPt C (k+1+peso (k+1) y) y := by
    rw [IsPeriodicPt,IsFixedPt,CodexBSaldoAtajo.mapa]
    exact e
  refine ⟨d+peso d z,?_⟩
  rw [largo,final,CodexBSaldoAtajo.mapa]
  exact v.minimalPeriod_pos (by omega)

theorem cuenta (x k : ℕ) :
    peso (saldo 0 k x+1) x=triples k x+C^[k] x%2 := by
  induction k with
  | zero => rw [cero];simp [peso,triples]
  | succ k ih =>
    have s1 := suma_cuentas k x
    have s2 := suma_cuentas (k+1) x
    have b : saldo 0 (k+1) x=saldo 0 k x+cobra 0 (C^[k] x) := by
      rw [suma,uno,cero,add_zero]
    have eq (i : ℕ) : mitades i x=saldo 0 i x := by simp [saldo]
    rw [eq] at s1 s2
    rw [b] at s2 ⊢
    rw [iterate_succ_apply']
    by_cases p : C^[k] x%2=0
    · have u : T (C^[k] x)=C (C^[k] x) := by rw [T,ite_eq_left p,C_par p]
      rw [cobra,ite_eq_left p] at s2 ⊢
      rw [CodexBImparesDistintos.peso_uno,ih,pasa,u]
      omega
    rw [cobra,ite_eq_right p,add_zero] at s2 ⊢
    rw [ih,C_impar (by omega)]
    omega

theorem a_atajo (p : 0<largo z s) : Vuelta z (H z s) (W z s) := by
  refine ⟨divisiones p,saldo 0 s z+1,?_⟩
  rw [pasa]
  have v := pasa (final z s) (largo z s)
  have t := cuenta (final z s) (largo z s)
  have q : saldo 0 (largo z s) (final z s)=H z s := by simp [saldo,H]
  rw [q,vuelta,iterar] at v
  rw [q,vuelta,peso] at t
  exact ⟨v,by unfold W;unfold final at *;omega⟩

theorem gira (t : Trazo h w y y) (i : ℕ) : Trazo h w (iterar i y) (iterar i y) := by
  have a := Cota.sumaPeso i h y
  rw [Nat.add_comm i,Cota.sumaPeso,t.1,t.2] at a
  exact ⟨by rw [←sumar,Nat.add_comm,sumar,t.1],by omega⟩

theorem repite (t : Trazo h w y y) (i : ℕ) : Trazo (h*i) (w*i) y y := by
  induction i with
  | zero => simp [Trazo,iterar,peso]
  | succ i ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact junta ih t

end CodexBVueltaAtajo
#print axioms CodexBVueltaAtajo.repeticion
#print axioms CodexBVueltaAtajo.cuenta
#print axioms CodexBVueltaAtajo.a_atajo
#print axioms CodexBVueltaAtajo.gira
#print axioms CodexBVueltaAtajo.repite
