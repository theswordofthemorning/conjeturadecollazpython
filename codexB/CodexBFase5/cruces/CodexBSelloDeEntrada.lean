import CodexBCopiaDelCamino

/- Codex B · Una coordenada ternaria para cambiar el destino de
   una llegada sin alterar su existencia. El ajuste elimina la
   dependencia de la puerta en las llegadas de 28. -/
namespace CodexBSelloDeEntrada
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBUltimoBrazo CodexBNudoCorto
open CodexBNudoDeV (En origen)
open CodexBCincoPuertas CodexBTextoDeUves CodexBFilasDeLectura
open CodexBDosExcepciones
open CodexBCorteCatorce (tritos)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s t u x y z w b : ℕ} {d : Pieza}

def ajuste (s : ℕ) :=
  if s%9=0 then 991 else if s%9=1 then 799 else if s%9=3 then 1279
  else if s%9=6 then 1567 else 511

def sello (s x : ℕ) := 4096*V x+ajuste s
def largo (r : ℕ) := 8192+6561*iterar 16 r
def corto (r s : ℕ) := 4096*iterar 14 r+ajuste s

theorem ajuste_puerta (s : ℕ) :
    4096*iterar 12 (puerta s)+ajuste s=8192+6561*puerta s := by
  rw [puerta,ajuste];split_ifs <;> decide +kernel

theorem igual (p : Nudo r s x z) : sello s z=8192+6561*iterar 16 x := by
  obtain ⟨j,k,e⟩ := CodexBRestosDeEntrada.clave p
  have := ajuste_puerta s
  rw [sello,k,e];omega

theorem llegada28 (p : Nudo r s x z) : sello s z ≡ largo r [MOD 3^(h r+3)] := by
  have e : iterar 16 (P r (x/589824))=iterar 16 r+3^(2+peso 16 r)*(x/589824) :=
    (CodexBResiduoTrazo.avanza r 16 2 _).1
  have f : iterar 16 x ≡ iterar 16 r [MOD 3^(2+peso 16 r)] := by
    rw [Nat.ModEq,origen p.1,e,Nat.add_mul_mod_self_left]
  rw [igual p,largo,h,show peso 16 r+7+3=8+(2+peso 16 r) by omega,pow_add 3 8]
  exact (f.mul_left' 6561).add_left _

theorem llegada14 (p : Cita r s 14 x z) :
    sello s z ≡ corto r s [MOD 3^(tritos r+3)] := by
  have b := (CodexBIntermedioNecesario.necesario p).1
  have f : iterar 14 x ≡ iterar 14 r [MOD 3^(tritos r+3)] := by
    have e : x=r+2^14*(36*(x/589824)) := by have := origen p.1;rw [P] at this;omega
    rw [Nat.ModEq,e,(alzar _ _ _).1,show tritos r+3=peso 14 r+2 by rw [tritos];omega,
      pow_add,show 3^peso 14 r*(36*(x/589824))=3^peso 14 r*3^2*(4*(x/589824)) by ring,
      Nat.add_mul_mod_self_left]
  rw [sello,corto,←p.2.2]
  exact (f.mul_left 4096).add_right _

theorem convierte (p : En s x) (q : En s y) (e : sello s x ≡ sello s y [MOD 3^(b+3)]) :
    x ≡ y [MOD 589824*3^b] := by
  rw [sello,sello,V,V] at e
  have a := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow_left (b+3)
    (by decide : Nat.Coprime 3 4096)) (e.add_right_cancel' _)
  rw [show b+3=1+(2+b) by omega,pow_add 3 1,pow_one] at a
  have f : x%65536=y%65536 := by have := p.2;have := q.2;omega
  rw [show 589824*3^b=65536*3^(2+b) by rw [pow_add,←mul_assoc];rfl]
  exact (Nat.modEq_and_modEq_iff_modEq_mul
    (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 65536 3))).mp
      ⟨f,Nat.ModEq.mul_left_cancel' (by decide) (a.add_right_cancel' _)⟩

theorem empareja (p : enlace d w z) (i : En s z) (q : En s y)
    (e : sello s z ≡ sello s y [MOD 3^(precio d+3)]) : ∃ v, enlace d v y := by
  have f := (simple _ _ _).mpr p
  have u : z ≡ y [MOD CodexBRectasDeRed.fin [d]] := convierte i q e
  obtain ⟨v,g⟩ := CodexBRectasDeRed.atras f u
  exact ⟨v,(simple _ _ _).mp g⟩

end CodexBSelloDeEntrada
#print axioms CodexBSelloDeEntrada.igual
#print axioms CodexBSelloDeEntrada.llegada28
#print axioms CodexBSelloDeEntrada.llegada14
#print axioms CodexBSelloDeEntrada.convierte
#print axioms CodexBSelloDeEntrada.empareja
