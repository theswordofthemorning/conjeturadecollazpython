import CodexBAvocetasLosCocientesDeLasCuatroRamas

/- Codex B · R1265 · Avocetas. Para una firma nueva basta encontrar un antecesor interior de la rama tres. A igual peso se obtiene uno para cada rama positiva menor. -/
namespace CodexBAvocetasSoloHaceFaltaLaUltimaRama
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasLaAlturaDeUnSoloRepresentante (Origen desde)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista estreno positiva testigo)
open CodexBAvocetasDosAntecesoresDelPisoInferior (Interior Libera Pendiente Reducida)
open CodexBAvocetasLaBajadaEsUnAntecesor (solo_firma)
open CodexBAvocetasTrasladarLaParejaAlta (baja)
open CodexBAvocetasElPesoUnoSeResuelveEnSeis (positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLosDosCocientesDeUnaVisita (inversa sube divide)
open CodexBAvocetasTodosLosPesosDelSufijo (recorta menor)
open CodexBAvocetasElPesoDeUnAntecesorInterior (corto tope)
open CodexBAvocetasUnaPruebaParaCadaPeso (Visita Cabe caracteriza)
open CodexBAvocetasLosCocientesDeLasCuatroRamas (partes grande corte abajo)

theorem visita (r : Nueva d w y) (p : 0<b) :
    Interior d (y+3^w*b) ↔ ∃u<w, Visita d (y+3^w*b) u := by
  constructor
  · rintro ⟨x,a,v,k,l,t⟩
    exact ⟨_,(corto r l t v p).1,x,a,v,k,l,rfl,t⟩
  rintro ⟨_,_,x,a,v,k,l,_,t⟩
  exact ⟨x,a,v,k,l,t⟩

theorem todas (r : Nueva d w y) (p : 0<b) (l : b≤c)
    (g : Interior d (y+3^w*c)) : Interior d (y+3^w*b) := by
  obtain ⟨i,f⟩ := r.1
  obtain ⟨u,h,v⟩ := (visita r (p.trans_le l)).mp g
  exact (visita r p).mpr ⟨u,h,abajo f h.le p l v⟩

theorem ultima (r : Nueva d w y) : Libera d w y ↔ Interior d (y+3^w*3) :=
  ⟨And.right,fun h=>⟨todas r (by decide) (by decide) h,h⟩⟩

theorem pendiente (d w y : ℕ) :
    Pendiente d w y ↔ 0<w ∧ Nueva d w y ∧ ¬Interior d (y+3^w*3) := by
  rw [solo_firma]
  exact and_congr_right fun _=>and_congr_right fun r=>not_congr (ultima r)

end CodexBAvocetasSoloHaceFaltaLaUltimaRama
#print axioms CodexBAvocetasSoloHaceFaltaLaUltimaRama.visita
#print axioms CodexBAvocetasSoloHaceFaltaLaUltimaRama.todas
#print axioms CodexBAvocetasSoloHaceFaltaLaUltimaRama.ultima
#print axioms CodexBAvocetasSoloHaceFaltaLaUltimaRama.pendiente
