import CodexBAvocetasUnDestinoPorCadaPerfilEnRiesgo

/- Codex B · R1520 · Avocetas. El número de orígenes en riesgo para toda la sucesión infinita de respuestas no supera dos H más uno veces el cardinal de la imagen H. -/
namespace CodexBAvocetasUnSoloMargenParaElPerfilCompleto
open Salidas (T iterar sumar)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasCuantoPuedeCubrirUnaFamilia (Visitan cubre)
open CodexBAvocetasDosListasParaElMismoDestino (conPlazo libres con sin)
open CodexBAvocetasLaImagenDeBloquesEnteros (mapa)
open CodexBAvocetasUnCortePosteriorQueSirveSiempre (plazo)
open CodexBAvocetasMenosDeLaMitadEnLaImagenPosterior (cotas ahorro)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
variable {P R U₀ X₀ Z₀ : Finset ℕ}
open CodexBAvocetasLaFechaDelSocioSePuedeCortar (Espera provisionales errores prueba firme distancia llega)
open CodexBAvocetasLosPrimerosPasosDeVariasOrbitas (tramos esta cuenta)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (anterior)
open CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta (Estima Riesgo riesgos alguno fuera hecho)
open CodexBAvocetasUnDestinoPorCadaPerfilEnRiesgo (indice valor grupo elegido distintos llegan)

theorem imagen (H N : ℕ) :
    (grupo H N).image (iterar H)⊆tramos (mapa H N) (H+1) := by
  intro y t
  obtain ⟨z,l,rfl⟩ := mem_image.mp t
  obtain ⟨n,a,rfl⟩ := mem_image.mp l
  have c := elegido a
  have b := (prueba.mp c.2.1).1.2
  rw [valor,←sumar,add_comm (indice H N n) H,sumar]
  exact esta (mem_image.mpr ⟨n,mem_range.mpr b,rfl⟩) (Nat.lt_succ_of_le c.1)

theorem margen (H N : ℕ) : (riesgos H N).card≤(2*H+1)*(mapa H N).card := by
  have u := cubre (llegan H N) H
  rw [distintos] at u
  have v := (card_le_card (imagen H N)).trans (cuenta ..)
  calc
    _ ≤ (H+1)*(mapa H N).card+H*(mapa H N).card := u.trans (Nat.add_le_add_right v _)
    _ = _ := by ring

end CodexBAvocetasUnSoloMargenParaElPerfilCompleto
#print axioms CodexBAvocetasUnSoloMargenParaElPerfilCompleto.imagen
#print axioms CodexBAvocetasUnSoloMargenParaElPerfilCompleto.margen
