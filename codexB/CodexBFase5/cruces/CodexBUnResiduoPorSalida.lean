import CodexBTodasLasSalidas

/- Codex B · Para un padre inicial, cada destino y cada sufijo
   admitido corresponden exactamente a un índice módulo 2^27. -/
namespace CodexBUnResiduoPorSalida
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBArranque (P Padre)
open CodexBNudoDeV (En origen dentro)
open CodexBUltimoBrazo (V)
open CodexBOncePasosDeV (sirve)
open CodexBCruceVeintisiete (por construye)
open CodexBDeCualquierPadreACualquiera (Cruce pasa unico)
open CodexBResiduoTrazo (avanza)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s a b y x z u v q t i j : ℕ}

theorem destino (l : por r s q y x) (d : por a s q z u) :
    iterar 16 y ≡ iterar 16 z [MOD 2^27] := by
  obtain ⟨_,h,⟨m,c⟩,e⟩ := l
  obtain ⟨_,g,⟨n,f⟩,k⟩ := d
  have w : iterar 27 y ≡ iterar 27 z [MOD 2^16] := by
    rw [e,k,V,V,Nat.ModEq];have := h.2;have := g.2;omega
  rw [show 27=16+11 by rfl,sumar,sumar,c,f,(alzar _ _ _).1,(alzar 11 q n).1] at w
  have b : m ≡ n [MOD 2^16] := Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow 16 (peso 11 q) (by decide : Nat.Coprime 2 3)) (Nat.ModEq.add_left_cancel rfl w)
  rw [c,f]
  exact (b.mul_left' 2048).add_left q

theorem indice : iterar 16 (P r t)=iterar 16 r+3^(2+peso 16 r)*t := (avanza r 16 2 t).1

theorem iguales (h : iterar 16 (P r i) ≡ iterar 16 (P r j) [MOD 2^27]) :
    i ≡ j [MOD 2^27] := by
  rw [indice,indice] at h
  exact Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow 27 (2+peso 16 r) (by decide : Nat.Coprime 2 3))
    (Nat.ModEq.add_left_cancel rfl h)

theorem una (h : Padre r) (l : Padre s) (g : sirve (peso 16 r) q (V s%27)) :
    ∃ u<2^27, ∃ v<3^17, (∀ n, por r s q (P r (u+2^27*n)) (P s (v+3^17*n))) ∧
    ∀ i, (∃ x, por r s q (P r i) x) ↔ i%2^27=u := by
  obtain ⟨u,m,v,k,e⟩ := construye h l g
  have z : por r s q (P r u) (P s v) := by simpa using e 0
  refine ⟨u,m,v,k,e,fun i=>⟨?_,?_⟩⟩
  · rintro ⟨x,d⟩
    exact Eq.trans (iguales (destino d z)) (Nat.mod_eq_of_lt m)
  intro f
  have td := Nat.mod_add_div i (2^27)
  rw [f] at td
  exact ⟨_,td ▸ e (i/2^27)⟩

theorem separa (h : sirve (peso 16 r) q (V s%27)) (l : por r s q y x)
    (g : sirve (peso 16 r) t (V b%27)) (d : por r b t y z) : q=t ∧ s=b := by
  have e := unico (pasa l h) (pasa d g)
  obtain ⟨m,c⟩ := l.2.2.1
  obtain ⟨n,f⟩ := d.2.2.1
  have := l.2.1.2
  have := d.2.1.2
  have := h.1
  have := g.1
  omega

theorem traslada (p : Padre a) (l : por r s q y x) (g : sirve (peso 16 r) q (V s%27))
    (w : peso 16 r=peso 16 a) (h : iterar 16 y ≡ iterar 16 (P a j) [MOD 2^27]) :
    ∃ z, por a s q (P a j) z := by
  rw [w] at g
  obtain ⟨u,m,v,k,e,b⟩ := una p l.2.1.1 g
  have z : por a s q (P a u) (P s v) := by simpa using e 0
  apply (b j).mpr
  exact Eq.trans (iguales (h.symm.trans (destino l z))) (Nat.mod_eq_of_lt m)

end CodexBUnResiduoPorSalida
#print axioms CodexBUnResiduoPorSalida.destino
#print axioms CodexBUnResiduoPorSalida.una
#print axioms CodexBUnResiduoPorSalida.separa
#print axioms CodexBUnResiduoPorSalida.traslada
