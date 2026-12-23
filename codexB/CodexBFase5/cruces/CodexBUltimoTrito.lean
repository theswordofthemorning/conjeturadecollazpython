import CodexBPeriodoDeRed

/- Codex B · En el ejemplo del trito 67 el valor que debería
   verse en el paso 16 es -1 módulo 3^16 y su trito siguiente
   exige una cabecera ajena a los 6800 padres. -/
namespace CodexBUltimoTrito
open Salidas Reinicios QuinceMenos CodexBRestosDeEntrada CodexBTextoDeUves
open CodexBPrevioDeV CodexBUltimoBrazo CodexBCincoPuertas CodexBArranque
open CodexBNudoDeV (En origen)
variable {x y r : ℕ}

def evita (r : ℕ) :=
  86093441%3^(2+peso 16 r)≠iterar 16 r%3^(2+peso 16 r)
instance (r : ℕ) : Decidable (evita r) := by unfold evita;infer_instance

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 60000 in
theorem tabla : pendientes.all (fun r=>decide (evita r))=true := by decide +kernel

attribute [local irreducible] T iterar peso pendientes
theorem imposible (p : En r x) (h : iterar 16 x%387420489=86093441) : False := by
  have f : evita r := of_decide_eq_true (List.all_eq_true.mp tabla _ p.1)
  have d : 3^(2+peso 16 r)∣387420489 := Nat.pow_dvd_pow 3
    (by have := (ancho p).2;omega : 2+peso 16 r≤18)
  have u : iterar 16 (P r (x/589824))=iterar 16 r+3^(2+peso 16 r)*(x/589824) :=
    (CodexBResiduoTrazo.avanza r 16 2 _).1
  apply f
  rw [←h,Nat.mod_mod_of_dvd _ d,origen p,u,
    Nat.add_mul_mod_self_left]

theorem aislado (p : y%9=6) (a : V y%19683∉catorce)
    (e : (1983+4096*(V y/6561))%387420489=86093441) : ¬previo y := by
  rintro ⟨d,x,h⟩
  cases d with
  | una r s => exact a (corto h)
  | dos r s =>
    rw [enlace] at h
    have q : puerta s=1983 := by
      have f := h.2.1.2
      rw [puerta];split_ifs <;> omega
    obtain ⟨j,u,v⟩ := clave h
    rw [q,show iterar 12 1983=3178 by decide +kernel] at v
    apply imposible h.1
    rwa [u,q,←show V y/6561=j by omega]

end CodexBUltimoTrito
#print axioms CodexBUltimoTrito.tabla
#print axioms CodexBUltimoTrito.imposible
#print axioms CodexBUltimoTrito.aislado
