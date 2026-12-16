/- En el rango completo hay desvíos que no pasan por A ni por 2A+1
   en sus fechas de T antes del plazo. -/
import BifurcacionGiroY
namespace DesvioGiroY
open Salidas VecinasPrefijo TerminalesHuella GiroY SustituirY BifurcacionGiroY
open InduccionImpares

theorem caso :
    Giro 1 0 9864 6242 ∧ 9864<2^(13+1) ∧ 6242<2^(13+1) ∧
    2^(13+1)≤izquierda 0 9864 ∧ 14597<2^(13+1) ∧ Elegido (2*14597+1) := by
  refine ⟨⟨by decide,8323,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,
    by unfold izquierda;decide,by decide,?_⟩
  unfold Elegido IndiceTerminal.Clases
  dsimp
  decide

theorem ruta : Ruta 38352325 449441 := by
  have a : Baja 38352325 28764244 := Or.inr (Or.inl ⟨by decide,by decide,by decide⟩)
  have b : Baja 28764244 14382122 := Or.inl ⟨by decide,by decide⟩
  have c : Baja 14382122 7191061 := Or.inl ⟨by decide,by decide⟩
  have d : Baja 7191061 3595530 := Or.inr (Or.inr (Or.inr
    ⟨by decide,by decide,by decide,10786593,⟨1,3595531,by decide,by decide,by decide⟩,by decide⟩))
  have e : Baja 3595530 1797765 := Or.inl ⟨by decide,by decide⟩
  have f : Baja 1797765 898882 := Or.inr (Or.inr (Or.inr
    ⟨by decide,by decide,by decide,2696649,⟨1,898883,by decide,by decide,by decide⟩,by decide⟩))
  have g : Baja 898882 449441 := Or.inl ⟨by decide,by decide⟩
  exact unir (uno a) (unir (uno b) (unir (uno c) (unir (uno d)
    (unir (uno e) (unir (uno f) (uno g))))))

theorem toca : Toca (6*13/5) (81*14597+20) (72*6242+17) := by
  refine ⟨14,by decide,?_⟩
  rw [show iterar 14 (81*14597+20)=38352325 by decide]
  exact ruta

theorem falta : ∀ i : Fin 16, iterar i.val (81*14597+20)≠72*6242+17 ∧
    iterar i.val (81*14597+20)≠2*(72*6242+17)+1 := by decide

end DesvioGiroY
#print axioms DesvioGiroY.caso
#print axioms DesvioGiroY.toca
#print axioms DesvioGiroY.falta
