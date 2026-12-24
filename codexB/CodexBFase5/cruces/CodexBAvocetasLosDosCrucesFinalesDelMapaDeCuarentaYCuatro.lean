import CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido

/- Codex B · R1681 · Avocetas. El núcleo comprueba los pesos y los destinos del primer cruce para los dos últimos supervivientes, además de su reunión en los pasos catorce y ocho. -/
namespace CodexBAvocetasLosDosCrucesFinalesDelMapaDeCuarentaYCuatro
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasEmpezarDespuesDelMinimo (Firme)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite siguiente)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza decide_pesos)
open CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido (Primer Corte mirar correcto verifica primero)

theorem menor : Corte 688 13179928405231 434 12075373777289 :=
  primero (by decide +kernel) (by decide +kernel)

theorem mayor : Corte 682 16680846887871 430 12075373777289 :=
  primero (by decide +kernel) (by decide +kernel)

theorem juntos : iterar 14 13179928405231=142503953686625 ∧
    iterar 8 16680846887871=142503953686625 := by decide +kernel

theorem dos (x : ℕ) (t : Previa 681 x → x=13179928405231 ∨ x=16680846887871) :
    Cruza 688 x := by
  by_contra g
  have v : Previa 681 x := fun i l=>le_of_not_gt fun a=>g ⟨i,by omega,a⟩
  rcases t v with rfl|rfl
  · exact g ⟨688,le_rfl,menor.1.2⟩
  exact g ⟨682,by decide,mayor.1.2⟩

end CodexBAvocetasLosDosCrucesFinalesDelMapaDeCuarentaYCuatro
#print axioms CodexBAvocetasLosDosCrucesFinalesDelMapaDeCuarentaYCuatro.menor
#print axioms CodexBAvocetasLosDosCrucesFinalesDelMapaDeCuarentaYCuatro.mayor
#print axioms CodexBAvocetasLosDosCrucesFinalesDelMapaDeCuarentaYCuatro.juntos
#print axioms CodexBAvocetasLosDosCrucesFinalesDelMapaDeCuarentaYCuatro.dos
