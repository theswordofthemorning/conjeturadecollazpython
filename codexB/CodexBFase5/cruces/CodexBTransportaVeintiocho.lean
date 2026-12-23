import CodexBTransportaCatorce

/- Codex B · El destino de 28 conserva la etiqueta completa,
   pues la puerta determina también los dos últimos tritos. -/
namespace CodexBTransportaVeintiocho
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBUltimoBrazo
open CodexBNudoDeV (En)
open CodexBNudoCorto CodexBCincoPuertas CodexBProyeccionBinaria
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s t u i x y z w b : ℕ}

theorem divide (h : i<4096) (p : i+4096*x ≡ y [MOD 2^(28+b)]) :
    ∃ j, y=i+4096*j ∧ x ≡ j [MOD 2^(16+b)] := by
  rw [show 28+b=12+(16+b) by omega,pow_add 2 12,show 2^12=4096 by decide] at p
  have f : (i+4096*x)%4096=y%4096 := Nat.ModEq.of_mul_right _ p
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h] at f
  have g : y=i+4096*(y/4096) := by rw [f,Nat.mod_add_div]
  rw [g] at p
  exact ⟨_,g,Nat.ModEq.mul_left_cancel' (by decide : 4096≠0) (p.add_left_cancel' _)⟩

theorem transfiere (p : Nudo r t x z) (q : En s y)
    (f : iterar 16 x ≡ iterar 16 y [MOD 2^(28+b)]) :
    ∃ w, Nudo s t y w ∧ z ≡ w [MOD 2^(16+b)] := by
  obtain ⟨i,g,a⟩ := CodexBRestosDeEntrada.clave p
  have m := cinco p.2.1.1
  rw [g] at f
  obtain ⟨j,h,v⟩ := divide m.1 f
  have l : iterar 28 y=iterar 12 (puerta t)+6561*j := by
    rw [show 28=16+12 by decide,Salidas.sumar,h,(levanta m _).1]
  let w := (iterar 28 y-1)/3
  have d : iterar 28 y=V w ∧ z%9=w%9 := by unfold w V;rw [V] at a;omega
  have k := (v.mul_left 6561).add_left (iterar 12 (puerta t))
  rw [←a,←l,d.1,V,V] at k
  have e : z ≡ w [MOD 2^(16+b)] :=
    Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3))
      (k.add_right_cancel' 1)
  have i0 : z%589824=w%589824 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 65536)).mp
      ⟨d.2,(esquina e).1⟩
  exact ⟨w,⟨q,⟨p.2.1.1,i0.symm.trans p.2.1.2⟩,⟨j,h⟩,d.1⟩,e⟩

end CodexBTransportaVeintiocho
#print axioms CodexBTransportaVeintiocho.divide
#print axioms CodexBTransportaVeintiocho.transfiere
