import CodexBAvocetasLaFechaDelSocioSePuedeCortar

/- Codex B · R1517 · Avocetas. El número de falsos ganadores en d no supera H menos d más uno veces el cardinal de la imagen H para todo H mayor o igual que d. -/
namespace CodexBAvocetasLaCotaDeTodasLasLlegadasTardias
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

theorem inyeccion (l : d≤H) :
    ((errores d H N).image (iterar d)).card=(errores d H N).card := by
  apply card_image_of_injOn
  intro x a y b e
  have h := (prueba.mp (mem_sdiff.mp a).1).2
  have t := (prueba.mp (mem_sdiff.mp b).1).2
  exact (le_of_not_gt fun v=>h _ v _ l e.symm).antisymm (le_of_not_gt fun v=>t _ v _ l e)

theorem visita (d H N : ℕ) :
    Visitan (mapa H N) ((errores d H N).image (iterar d)) := by
  intro y a
  obtain ⟨n,l,rfl⟩ := mem_image.mp a
  exact llega l

theorem incluye (l : d≤H) :
    ((errores d H N).image (iterar d)).image (iterar (H-d))⊆mapa H N := by
  intro y t
  obtain ⟨x,g,rfl⟩ := mem_image.mp t
  obtain ⟨n,a,rfl⟩ := mem_image.mp g
  have u := (prueba.mp (mem_sdiff.mp a).1).1.2
  exact mem_image.mpr ⟨n,mem_range.mpr u,by rw [←sumar,Nat.add_sub_of_le l]⟩

theorem limite (l : d≤H) :
    (errores d H N).card≤(H-d+1)*(mapa H N).card := by
  have u := cubre (visita d H N) (H-d)
  rw [inyeccion l] at u
  rw [Nat.succ_mul,add_comm]
  exact u.trans (Nat.add_le_add_right (card_le_card (incluye l)) _)

end CodexBAvocetasLaCotaDeTodasLasLlegadasTardias
#print axioms CodexBAvocetasLaCotaDeTodasLasLlegadasTardias.inyeccion
#print axioms CodexBAvocetasLaCotaDeTodasLasLlegadasTardias.visita
#print axioms CodexBAvocetasLaCotaDeTodasLasLlegadasTardias.incluye
#print axioms CodexBAvocetasLaCotaDeTodasLasLlegadasTardias.limite
