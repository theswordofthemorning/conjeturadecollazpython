import CodexBPendienteNecesaria

/- Codex B · La condición de las once fechas es necesaria y
   suficiente. No hay excepciones pequeñas. -/
namespace CodexBTodasLasSalidas
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBArranque (P Padre traslada)
open CodexBNudoDeV (En origen dentro)
open CodexBUltimoBrazo (V)
open CodexBOncePasosDeV (sirve peso_maximo)
open CodexBCruceVeintisiete (por)
open CodexBDeCualquierPadreACualquiera (Cruce pasa)
open CodexBPendienteNecesaria (todos valida_iff)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s y x q j l : ℕ}

theorem levanta (e : iterar 16 y=q+2048*j) (b : l≤11) :
    peso (16+l) y=peso 16 y+peso l q := by
  rw [Cota.sumaPeso,e,show q+2048*j=q+2^l*(2^(11-l)*j) by
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le b];rfl,(alzar _ _ _).2]

theorem caracteriza (h : Cruce y x) (a : En r y) (b : En s x)
    (m : q<2048) (e : iterar 16 y=q+2048*j) :
    sirve (peso 16 r) q (V s%27) := by
  have u : peso 16 y=peso 16 r := by rw [origen a,traslada _ le_rfl]
  have w := h.impares
  rw [show 27=16+11 by rfl,levanta e le_rfl,u] at w
  refine ⟨m,w,valida_iff.mpr ⟨?_,?_⟩,?_⟩
  · intro i _ z
    have k := todos h (by omega : 0<16+i) (by omega)
    rwa [levanta e z,u,pow_add,pow_add] at k
  · rw [←pow_add,w];decide
  intro k _ hk
  have t : iterar 27 y%27=V s%27 := by
    rw [h.vertice,V,V]
    have := b.2;omega
  rw [show 27=16+11 by rfl,sumar,e,(alzar _ _ _).1] at t
  rw [(alzar _ _ _).1,←t]
  by_cases p : peso 16 r=16
  · have f : peso 11 q=2 := by omega
    have g := peso_maximo (u.trans p)
    specialize hk p
    rw [e] at g
    rw [f];omega
  have d := CodexBTrazo.cota 16 r
  obtain ⟨c,v⟩ := pow_dvd_pow 3 (by omega : 3≤peso 11 q)
  rw [v,show (3:ℕ)^3=27 by decide,show (16:ℕ)+11=27 by rfl,mul_assoc,mul_assoc _ _ j,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]

theorem iff (a : En r y) (b : En s x) : Cruce y x ↔
    ∃ q, sirve (peso 16 r) q (V s%27) ∧ por r s q y x := by
  constructor
  · intro h
    have e := (Nat.mod_add_div (iterar 16 y) 2048).symm
    exact ⟨_,caracteriza h a b (Nat.mod_lt _ (by decide)) e,a,b,⟨_,e⟩,h.vertice⟩
  rintro ⟨q,g,p⟩
  exact pasa p g

end CodexBTodasLasSalidas
#print axioms CodexBTodasLasSalidas.caracteriza
#print axioms CodexBTodasLasSalidas.iff
