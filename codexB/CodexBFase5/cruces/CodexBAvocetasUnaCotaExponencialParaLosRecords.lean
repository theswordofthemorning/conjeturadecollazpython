import CodexBAvocetasLasDosImagenesNoSeMezclan

/- Codex B · R1292 · Avocetas. A peso n en altura 2n hay al menos 2^n salidas. Cada una se recupera de un récord de altura a lo sumo 4n. -/
namespace CodexBAvocetasUnaCotaExponencialParaLosRecords
open Salidas (T iterar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso elige sube limite)
open CodexBAvocetasTrasladarLaParejaAlta (baja)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil estreno)
open CodexBAvocetasDosAntecesoresDelPisoInferior (Pendiente Reducida)
open CodexBAvocetasLaPrimeraAlturaDeCadaResto (altura origen inicio crece recorta_resto)
open CodexBAvocetasElPrecioDeCadaPesoMenor (cota)
open CodexBAvocetasElMaximoDeLasAlturasTernarias (nivel pico domina umbral alcanza extremos)
open CodexBAvocetasElMaximoEnLaAlturaDelResto (escala)
open CodexBAvocetasElResponsableTambienEsPregunta (Record entra origen_maximo)
open CodexBAvocetasUnMaximoSinEmpates (unidad no_iguales)
open CodexBAvocetasUnFinalCortoParaElMaximo (potencia)
open CodexBAvocetasDeUnaColumnaBinariaATres (preimagen)
open CodexBAvocetasCuantasParejasHayEnLaLista (preguntas nuevas exacta)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasAnadirUnTritoSinCambiarLosAnteriores (levanta muchos)
open CodexBAvocetasCuantoCuestaBorrarUnPrefijoDePesos (techo antes piso minimo)
open CodexBAvocetasTodoRestoAlcanzaUnRecord (extiende barato sin_tope)
open CodexBAvocetasLasListasQueSeCuentan (pendientes records miembro presente cotas conserva)
open CodexBAvocetasLasSalidasSeInyectanEnLosRecords (salidas aqui compara suficiente)
open CodexBAvocetasLosDosExtremosDeUnaFirma (non par)
open CodexBAvocetasCincoNivelesDeMargen (eleva)
open CodexBAvocetasDosLetrasQueSePuedenLeer (uno dos letra ambas restos primero segundo)
open CodexBAvocetasLasDosImagenesNoSeMezclan (uno_mas dos_mas bajo suma)

theorem orden (l : d≤e) : salidas d w⊆salidas e w := by
  intro y r
  obtain ⟨i,f⟩ := (aqui ..).mp r
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  exact (aqui ..).mpr ⟨_,eleva f k⟩

theorem base : 1≤(salidas 0 0).card := by
  apply card_pos.mpr
  exact ⟨0,(aqui ..).mpr ⟨0,by decide,by rw [peso],by rw [iterar]⟩⟩

theorem doble (n : ℕ) : 2^n≤(salidas (2*n) n).card := by
  induction n with
  | zero => exact base
  | succ n ih =>
    have t := suma (2*n) n
    have v := card_le_card (orden (w:=n) (Nat.le_succ (2*n)))
    rw [pow_succ,Nat.mul_succ 2 n, Nat.mul_two]
    exact (Nat.add_le_add (ih.trans v) ih).trans t

theorem crecen (n : ℕ) (p : 0<n) : 2^n≤(records (4*n)).card := by
  have v := suficiente p n
  rw [show n+n=2*n by omega, show n+3*n=4*n by omega] at v
  exact (doble n).trans v

theorem inferiores (l : 4≤d) : 2^(d/4)≤(pendientes d).card := by
  exact (crecen _ (by omega : 0<d/4)).trans
    ((card_le_card (conserva (by omega : 4*(d/4)≤d))).trans (cotas d).1)

end CodexBAvocetasUnaCotaExponencialParaLosRecords
#print axioms CodexBAvocetasUnaCotaExponencialParaLosRecords.orden
#print axioms CodexBAvocetasUnaCotaExponencialParaLosRecords.base
#print axioms CodexBAvocetasUnaCotaExponencialParaLosRecords.doble
#print axioms CodexBAvocetasUnaCotaExponencialParaLosRecords.crecen
#print axioms CodexBAvocetasUnaCotaExponencialParaLosRecords.inferiores
