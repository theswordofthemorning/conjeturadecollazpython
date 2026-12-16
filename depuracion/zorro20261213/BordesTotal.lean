/- Cada umbral tiene una obstrucción en la altura inmediatamente anterior. -/
import UmbralTotal
namespace BordesTotal
open RegresoTotal TramoGeneral ComponenteTerminal RelojTotal
open RetornoElegido InduccionImpares BifurcacionGiroY

theorem doce :
    2427<2^(12+1) ∧ Elegido (2*2427+1) ∧
    Primero (9*2427+2) (3*3587226+2) 18 ∧
    ¬Toca (6*12/5) (81*2427+20) (24*3587226+17) ∧
    Toca 15 (81*2427+20) (24*3587226+17) := by
  have g : Inicio (9*2427+2) 196607 0 := by unfold Inicio;decide
  have v : Bloque 196607 (3*3587226+2) 16 1 :=
    ⟨by decide,by decide,3,by decide,by decide,by decide⟩
  exact ⟨by decide,by unfold Elegido IndiceTerminal.Clases;dsimp;decide,
    RegresoTotal.fecha g v,fun e => (by decide : ¬contacto 0 16 1≤6*12/5)
      ((exacto g v).mp e),(exacto g v).mpr (by unfold contacto;decide)⟩

theorem veintinueve :
    636291451<2^(29+1) ∧ Elegido (2*636291451+1) ∧
    Primero (9*636291451+2) 4169295424916642 36 ∧ 6*29/5<36 := by
  have g : Inicio (9*636291451+2) 51539607551 0 := by unfold Inicio;decide
  have v : Bloque 51539607551 4169295424916642 34 1 :=
    ⟨by decide,by decide,3,by decide,by decide,by decide⟩
  exact ⟨by decide,by unfold Elegido IndiceTerminal.Clases;dsimp;decide,
    RegresoTotal.fecha g v,by decide⟩

theorem treintaCuatro :
    20361326440<2^(34+1) ∧
    Primero (9*20361326440+2) 37523658824249780 41 ∧ 6*34/5<41 := by
  have g : Inicio (9*20361326440+2) 412316860415 1 := by unfold Inicio;decide
  have v : Bloque 412316860415 37523658824249780 37 0 :=
    ⟨by decide,by decide,3,by decide,by decide,by decide⟩
  exact ⟨by decide,RegresoTotal.fecha g v,by decide⟩

end BordesTotal
#print axioms BordesTotal.doce
#print axioms BordesTotal.veintinueve
#print axioms BordesTotal.treintaCuatro
