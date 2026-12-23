import CodexBCorteEn3375
import CodexBPadresDelCruce

/- Codex B · Camino a través de los padres 159 y 33279.
   Los extremos intermedios no admiten una llegada corta.
   En el cruce final basta comparar dos viajeros. -/
namespace CodexBEntradaUnica
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBUltimoBrazo CodexBCortesPorPadre
open CodexBNudoCorto CodexBTextoDeUves CodexBDosExcepciones
open CodexBRedDeOmar CodexBRutaAbierta CodexBPrevioDeV
open CodexBSufijoDeCinco CodexBCertificaMinimo
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s t m x y z a b w n : ℕ}

def Menor (x y : ℕ) := ∀ w n, Ruta w y n → x≤w

theorem base (h : ¬previo x) : Menor x x := fun _ _ g=>(vacia g h).1.ge

theorem falta (p : Nudo r s x y) (e : r=159 ∨ s%9=6)
    (a : Cita t m 14 w y) : False := by
  have f : m=s := a.2.1.2.symm.trans p.2.1.2
  subst m
  rcases e with rfl|e
  · have g := CodexBRestosDeEntrada.prefijo p.1
    rw [show iterar 16 159=433 by decide +kernel] at g
    rcases CodexBDosLecturas.dos p a with l|l <;> rw [V] at l <;> omega
  have u := CodexBIntermedioNecesario.necesario a
  rw [e] at u
  exact (CodexBCuentaCatorce.datos a.1.1).1 u

theorem avanza (h : Menor x w) (p : Nudo r s w y) (e : r=159 ∨ s%9=6) : Menor x y := by
  intro u i q
  rcases CodexBRutaAbierta.ultima q with ⟨rfl,_⟩|⟨d,v,j,_,g,l,_⟩
  · exact (h _ _ (quieta w)).trans (orden (d:=.dos r s) p).le
  cases d with
  | una _ _ => exact (falta p e g).elim
  | dos _ _ =>
    have f := (atras g p).2
    subst v
    exact h _ _ l

theorem hasta (h : ¬previo x) (p : Nudo r 159 x y) (q : Nudo 159 t y w)
    (g : Nudo t 33279 w b) : Menor x b :=
  avanza (avanza (avanza (base h) p (.inr rfl)) q (.inl rfl)) g (.inr rfl)

theorem cruce (p : Nudo r s a z) (e : opuesto r) (l : ¬previo a)
    (q : Cita 33279 s 14 b z) (g : Menor x b) (i : a≤x) : Minima a := by
  have u : Ruta a z 2 := una (d:=.dos r s) p
  have f : Menor a z := by
    intro v j m
    rcases CodexBRutaAbierta.ultima m with ⟨rfl,_⟩|⟨d,o,k,_,c,h,_⟩
    · exact (sube u).1
    cases d with
    | una _ _ =>
      have d0 := (CodexBRegresaPorUves.corta c q).2.2
      subst o
      exact i.trans (g _ _ h)
    | dos _ _ =>
      have d0 := (atras c p).2
      subst o
      exact (vacia h l).1.ge
  by_contra! d0
  obtain ⟨v,o,L,K,t,j,k,d,_⟩ := CodexBDescartaPorPadre.criterio.mp d0
  rw [p.1.2,(CodexBCortesPorPadre.dos e).1] at d
  exact t.not_ge (f _ _ (une (abre k) (anterior (abre j) u d)))

theorem termina (h : Ruta x y n) (p : Menor x y) (e : Termina y) : Minima x :=
  perfil e h p

end CodexBEntradaUnica
#print axioms CodexBEntradaUnica.falta
#print axioms CodexBEntradaUnica.avanza
#print axioms CodexBEntradaUnica.hasta
#print axioms CodexBEntradaUnica.cruce
#print axioms CodexBEntradaUnica.termina
