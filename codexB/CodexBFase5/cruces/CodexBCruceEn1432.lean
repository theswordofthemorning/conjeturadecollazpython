import CodexBDel327679Al91
import CodexBDosVEnUna

/- Codex B · Una lista concreta de tres padres. El primero
   se reúne con el menor en 1432 y los tres coinciden en 2266. -/
namespace CodexBCruceEn1432
open Salidas (T iterar)
open Reinicios (peso)
open CodexBArranque (Padre P)
open CodexBNudoDeV (En)
open CodexBResiduoTrazo (avanza)
open CodexBVisita (Primera)
open CodexBRelojSinCota (vista)
open CodexBDel327679Al91 (X Y datos cambio todos)
open CodexBDosVEnUna (Dos dos)
set_option maxHeartbeats 6500000
set_option maxRecDepth 60000
set_option exponentiation.threshold 6000

theorem tercero : Padre 458751 := by unfold Padre;decide +kernel
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
set_option maxRecDepth 4000

theorem red (n : ℕ) : Dos 1430 835 (Y n) (X n) := by
  refine dos (todos n) ?_ (by norm_num) (by decide) (by decide) ?_
  · rw [cambio,(avanza _ _ _ _).2,datos.2.2.1]
  rw [X,P];omega

theorem padres (n : ℕ) : En 327679 (Y n) ∧ En 458751 (Y n/2) ∧ En 91 (X n) := by
  have d : 131072∣Y n+1 := dvd_trans (pow_dvd_pow 2 (by decide : 17≤1430)) (red n).pico
  have m : Y n%589824=327679 := by rw [Y,P,Nat.add_mul_mod_self_left]
  refine ⟨⟨datos.1,m⟩,⟨tercero,by omega⟩,datos.2.1,?_⟩
  rw [X,P,Nat.add_mul_mod_self_left]

theorem primera (n : ℕ) : Primera (Y n) 1432 ↔ ¬vista (Y n) 1430 :=
  (red n).primera

theorem tres (n : ℕ) :
    Y n/2<X n ∧ X n<Y n ∧
    iterar 1432 (Y n)=iterar 1431 (Y n/2) ∧
    iterar 2266 (Y n)=iterar 2265 (Y n/2) ∧
    iterar 2265 (Y n/2)=T (X n) ∧ vista (X n) 1 :=
  ⟨(red n).segundo.2.1,(todos n).tacha.2.1,(red n).corta,
    (todos n).encuentro.trans (red n).larga.symm,(red n).larga,(red n).inicial⟩

end CodexBCruceEn1432
#print axioms CodexBCruceEn1432.red
#print axioms CodexBCruceEn1432.padres
#print axioms CodexBCruceEn1432.primera
#print axioms CodexBCruceEn1432.tres
