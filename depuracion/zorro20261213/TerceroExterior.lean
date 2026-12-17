/- Un testigo de la ampliación 25 a 26. El censo comprueba
   por separado la necesidad del tercero y la pertenencia a la base. -/
import InduccionImpares
namespace TerceroExterior
open Salidas VecinasPrefijo TerminalesHuella RedHuellas InduccionImpares
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

theorem codigos : Elegido 7283691 ∧ ¬Elegido 3836677 ∧ ¬Elegido 5913121 := by
  unfold Elegido IndiceTerminal.Clases
  omega

theorem resto : Terminal 94609927 ∧ Terminal 44902759 := by
  constructor
  · exact (clase (by decide : 0<94609927)).mpr
      (.inr ⟨by decide,319308507,⟨3,11826241,by decide,by decide,by decide⟩,by decide⟩)
  exact (clase (by decide : 0<44902759)).mpr
    (.inr ⟨by decide,151546815,⟨3,5612845,by decide,by decide,by decide⟩,by decide⟩)

theorem pasoPropio : iterar 29 (origen 7283691)=212872337 := by decide +kernel

theorem adelantada : Ruta (iterar 26 (origen 3836677)) 212872337 := by
  rw [show iterar 26 (origen 3836677)=8073380483 by decide +kernel]
  have a : Baja 8073380483 4036690241 :=
    .inr (.inr (.inr ⟨by decide,by decide,rfl,18165106089,
      ⟨2,2018345121,by decide,by decide,by decide⟩,by decide⟩))
  have b : Baja 4036690241 3027517681 := by unfold Baja; omega
  have c : Baja 3027517681 2270638261 := by unfold Baja; omega
  have d : Baja 2270638261 1135319130 :=
    .inr (.inr (.inr ⟨by decide,by decide,rfl,3405957393,
      ⟨1,1135319131,by decide,by decide,by decide⟩,by decide⟩))
  have e : Baja 1135319130 567659565 := by unfold Baja; omega
  have f : Baja 567659565 425744674 := by unfold Baja; omega
  have g : Baja 425744674 212872337 := by unfold Baja; omega
  exact ⟨7,.paso a (.paso b (.paso c (.paso d (.paso e (.paso f (.paso g (.fin _)))))))⟩

theorem unirLados : Red 4194304 26 (origen 7283691) (origen 5913121) := by
  have x : Dentro 4194304 26 (origen 7283691) 378439708 := by
    rw [← show iterar 25 (origen 7283691)=378439708 by decide +kernel]
    exact inicio (k:=3641845) (by decide) (.inr rfl) (by decide)
  have y : Dentro 4194304 26 (origen 3836677) 212872337 := by
    intro s p
    exact .hoja (l:=1918338) (by decide) (.inr rfl)
      ⟨26,by decide,unir adelantada p.1,p.2⟩
  have z : Dentro 4194304 26 (origen 5913121) 44902759 := by
    rw [← show iterar 4 (origen 5913121)=44902759 by decide +kernel]
    exact inicio (k:=2956560) (by decide) (.inr rfl) (by decide)
  have a : Baja 378439708 189219854 := by unfold Baja; omega
  have b : Baja 189219854 126146569 := by unfold Baja; omega
  have c : Baja 126146569 94609927 := by unfold Baja; omega
  have d : Baja 212872337 141914891 := by unfold Baja; omega
  have e : Baja 141914891 94609927 := by unfold Baja; omega
  have f : Baja 212872337 159654253 := by unfold Baja; omega
  have g : Baja 159654253 119740690 := by unfold Baja; omega
  have h : Baja 119740690 59870345 := by unfold Baja; omega
  have i : Baja 59870345 44902759 := by unfold Baja; omega
  exact .unir (x _ ⟨⟨3,.paso a (.paso b (.paso c (.fin _)))⟩,resto.1⟩)
    (.unir (.vuelta (y _ ⟨⟨2,.paso d (.paso e (.fin _))⟩,resto.1⟩))
      (.unir (y _ ⟨⟨4,.paso f (.paso g (.paso h (.paso i (.fin _))))⟩,resto.2⟩)
        (.vuelta (z _ ⟨mismo _,resto.2⟩))))

end TerceroExterior
#print axioms TerceroExterior.codigos
#print axioms TerceroExterior.adelantada
#print axioms TerceroExterior.pasoPropio
#print axioms TerceroExterior.unirLados
