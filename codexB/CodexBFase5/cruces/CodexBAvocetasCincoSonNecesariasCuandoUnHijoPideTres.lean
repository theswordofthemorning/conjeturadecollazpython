import CodexBAvocetasElPrimerTritoQueCierraFijaLaDiferencia

/- Codex B · R2152 · Avocetas. Si un hijo necesita tres reglas y
los otros dos una cada uno, el mínimo del nodo es exactamente cinco.
La cota inferior admite cualquier comienzo, paso y reloj del rival. -/
namespace CodexBAvocetasCincoSonNecesariasCuandoUnHijoPideTres
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (Unica modulo)
open CodexBAvocetasSepararUnCatalogoEnTresListas (Cubre Alguna positivo sitio)
open CodexBAvocetasLaRecurrenciaExactaDelNumeroDeReglas (exacta una junta)
open CodexBAvocetasUnArbolFinitoParaUnNumeroDadoDeReglas (mas)
open CodexBAvocetasDosReglasPorNivelBastanParaAcotarLaProfundidad (reparte)

def Excepcion (x D U r : ℕ) := ¬Alguna (sitio x D U r) D (U+1)

variable {x D U r n : ℕ}

theorem tres (h : ¬Alguna x D U) (g : Cubre x D U n) : 3≤n := by
  obtain ⟨i,j,k,l,p,q,s⟩ := (exacta.mp g).2.resolve_left h
  have := positivo p
  have := positivo q
  have := positivo s
  omega

theorem niega (h : Excepcion x D U r) : ¬Alguna x D U :=
  fun g=>h (reparte g 1 r)

theorem minimo (l : r<3) (f : Excepcion x D U r) (g : Cubre x D U n) :
    5≤n := by
  obtain ⟨i,j,k,t,p,q,s⟩ := (exacta.mp g).2.resolve_left (niega f)
  have := positivo p
  have := positivo q
  have := positivo s
  unfold Excepcion at f
  interval_cases r
  · have := tres f p
    omega
  · have := tres f q
    omega
  · have := tres f s
    omega

theorem cinco (l : r<3) (f : Excepcion x D U r)
    (e : Cubre (sitio x D U r) D (U+1) 3)
    (a : ∀j<3,j≠r → Alguna (sitio x D U j) D (U+1)) :
    Cubre x D U n ↔ 5≤n := by
  refine ⟨minimo l f,fun h=>?_⟩
  apply mas _ h
  have b (i : ℕ) (p : i<3) (q : i≠r) := una (a i p q) (by decide : 0<1)
  interval_cases r
  · exact junta (by decide : 3+1+1≤5) e (b _ (by decide) (by decide)) (b _ (by decide) (by decide))
  · exact junta (by decide : 1+3+1≤5) (b _ (by decide) (by decide)) e (b _ (by decide) (by decide))
  · exact junta (by decide : 1+1+3≤5) (b _ (by decide) (by decide)) (b _ (by decide) (by decide)) e

end CodexBAvocetasCincoSonNecesariasCuandoUnHijoPideTres
#print axioms CodexBAvocetasCincoSonNecesariasCuandoUnHijoPideTres.tres
#print axioms CodexBAvocetasCincoSonNecesariasCuandoUnHijoPideTres.niega
#print axioms CodexBAvocetasCincoSonNecesariasCuandoUnHijoPideTres.minimo
#print axioms CodexBAvocetasCincoSonNecesariasCuandoUnHijoPideTres.cinco
