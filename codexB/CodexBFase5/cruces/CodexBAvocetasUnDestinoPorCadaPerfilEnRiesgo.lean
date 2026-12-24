import CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta

/- Codex B · R1519 · Avocetas. Cada origen en riesgo aporta un destino distinto visitado desde la imagen H y que vuelve a ella dentro de H pasos. -/
namespace CodexBAvocetasUnDestinoPorCadaPerfilEnRiesgo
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

open Classical in
noncomputable def indice (H N n : ℕ) : ℕ :=
  if t : n∈riesgos H N then Nat.find (hecho t) else H

noncomputable def valor (H N n : ℕ) := iterar (indice H N n) n
noncomputable def grupo (H N : ℕ) := (riesgos H N).image (valor H N)

theorem elegido (t : n∈riesgos H N) : Riesgo H N n (indice H N n) := by
  classical
  rw [indice,dite_eq_left t]
  exact Nat.find_spec (hecho t)

theorem distintos (H N : ℕ) : (grupo H N).card=(riesgos H N).card := by
  apply card_image_of_injOn
  intro x a y b e
  have c := elegido (show x∈riesgos H N from a)
  have l := elegido (show y∈riesgos H N from b)
  have u := (prueba.mp c.2.1).2
  have v := (prueba.mp l.2.1).2
  exact (le_of_not_gt fun w=>u _ w _ l.1 e.symm).antisymm (le_of_not_gt fun w=>v _ w _ c.1 e)

theorem pasa (a : Riesgo H N n d) :
    ∃y∈mapa H N,∃k,iterar k y=iterar d n := by
  obtain ⟨_,t,v⟩ := a
  rcases v with rfl|h
  · have z := (prueba.mp t).1.2
    exact ⟨_,mem_image.mpr ⟨n,mem_range.mpr z,rfl⟩,0,by rw [iterar]⟩
  exact llega (mem_sdiff.mpr ⟨t,fun w=>h (sin.mp w).2⟩)

theorem llegan (H N : ℕ) : Visitan (mapa H N) (grupo H N) := by
  intro y a
  obtain ⟨n,t,rfl⟩ := mem_image.mp a
  exact pasa (elegido t)

end CodexBAvocetasUnDestinoPorCadaPerfilEnRiesgo
#print axioms CodexBAvocetasUnDestinoPorCadaPerfilEnRiesgo.elegido
#print axioms CodexBAvocetasUnDestinoPorCadaPerfilEnRiesgo.distintos
#print axioms CodexBAvocetasUnDestinoPorCadaPerfilEnRiesgo.pasa
#print axioms CodexBAvocetasUnDestinoPorCadaPerfilEnRiesgo.llegan
