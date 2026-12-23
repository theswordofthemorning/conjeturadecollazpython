import CodexBNudoCorto
import CodexBPresupuestoDeRodeo
import CodexBOrdenTotalAfin

/- Codex B · Un sufijo de once pasos que llega a la V del menor
   en la fecha 27. El mayor todavía no ha bajado en la fecha 28. -/
namespace CodexBOncePasosDeV
open Salidas (T iterar sumar)
open Reinicios (alzar peso)
open CodexBArranque (Padre P bueno valida rasgo)
open CodexBCincoPuertas (ancho)
open CodexBPadresAltos (todas)
open CodexBNudoDeV (dentro)
open CodexBUltimoBrazo (V)
set_option maxHeartbeats 80000000
set_option maxRecDepth 8000
variable {y p q i j r s a : ℕ}

def toma (i a b c d e : ℕ) := if i=0 then a else if i=1 then b else if i=3 then c
  else if i=6 then d else e

def sufijo (p i : ℕ) := match p with
  | 11 => toma i 1087 1823 82 927 95
  | 12 => toma i 530 9 25 431 59
  | 13 => toma i 2 28 72 156 177
  | 14 => toma i 8 88 224 472 528
  | 15 => toma i 32 272 704 1416 1600
  | _ => toma i 128 848 168 160 832

def sirve (p q a : ℕ) :=
  q<2048 ∧ p+peso 11 q=18 ∧ bueno 11 q (3^p) (2^16)=true ∧
  ∀ j<3, (p=16 → (q+2048*j)%3=2) → iterar 11 (q+2048*j)%27=a

instance (p q a : ℕ) : Decidable (sirve p q a) := by unfold sirve;infer_instance

theorem tabla (h : 11≤p) (l : p≤16) (e : i=0 ∨ i=1 ∨ i=3 ∨ i=6 ∨ i=7) :
    sirve p (sufijo p i) (3*i+1) := by
  interval_cases p <;> rcases e with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes

theorem elige (h : Padre r) (l : Padre s) :
    sirve (peso 16 r) (sufijo (peso 16 r) (s%9)) (V s%27) := by
  have w := ancho (dentro h 0)
  rw [show V s%27=3*(s%9)+1 by unfold V;omega]
  exact tabla w.1 w.2 (rasgo (todas l)).2.1

theorem peso_maximo (h : peso 16 y=16) : iterar 16 y%3=2 := by
  have g := CodexBTrazo.cota 15 y
  have t (x : ℕ) : peso 1 x=x%2 := by rw [peso,peso,add_zero]
  rw [show 16=15+1 by rfl,Cota.sumaPeso,t] at h
  have e : iterar 15 y%2≠0 := by omega
  rw [show 16=15+1 by rfl,sumar,iterar,iterar,T,ite_eq_right e]
  omega

theorem final (v : sirve p q a) (l : p≤16) (c : p=16 → (q+2048*j)%3=2) :
    iterar 11 (q+2048*j)%27=a := by
  have g := Nat.mod_add_div j 3
  have d : p=16 → (q+2048*(j%3))%3=2 := by intro h;specialize c h;omega
  have b := v.2.2.2 (j%3) (Nat.mod_lt _ (by decide)) d
  have w := v.2.1
  have k : 2≤peso 11 q := by omega
  rw [show q+2048*j=q+2048*(j%3)+2^11*(3*(j/3)) by omega,(alzar _ _ _).1,
      (alzar 11 q _).2]
  obtain ⟨m,e⟩ := pow_dvd_pow 3 k
  rw [e,show 3^2*m*(3*(j/3))=27*(m*(j/3)) by ring,Nat.add_mul_mod_self_left]
  exact b

end CodexBOncePasosDeV
#print axioms CodexBOncePasosDeV.tabla
#print axioms CodexBOncePasosDeV.elige
#print axioms CodexBOncePasosDeV.peso_maximo
#print axioms CodexBOncePasosDeV.final
