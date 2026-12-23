import CodexBOrdenDelCruce

/- Codex B · Los plazos de 42 y de 98 bits son necesarios en cada
   padre de su grupo. La misma supresión de la última llegada en
   14 da testigos para ambos, sin examinar índices uno por uno. -/
namespace CodexBBitsDelCamino
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBPadresDelCruce CodexBRedDeOmar
open CodexBNudoCorto CodexBTextoDeUves CodexBDosExcepciones
open CodexBSubfamiliasDelCruce CodexBExtremosDeRama CodexBPeriodoPorPadre
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r t s v x y z a b w j k : ℕ}

def cambia (x j k : ℕ) := x+589824*(2^j*3^k)

theorem desplaza (p : Nudo r s x y) (j k : ℕ) :
    Nudo r s (cambia x (28+j) k) (cambia y j (peso 16 r+7+k)) := by
  have h := CodexBTrasladoDeFilas.larga28 p (2^j*3^k)
  rw [cambia,cambia,pow_add,pow_add 3 (peso 16 r+7) k,
    mul_assoc (2^28),mul_left_comm (2^j)]
  exact h

theorem ruta (p : Nudo r s x y) : CodexBRutaAbierta.Ruta x y 2 :=
  CodexBRutaAbierta.una (d:=.dos r s) p

theorem queda42 (p : Nudo t 33279 x b) (c : Cita 33279 3375 14 b z) (h : Inicio x) :
    Minima (cambia x 41 23) := by
  have f := desplaza p 13 23
  have l := inicial (CodexBTrasladoDeFilas.conserva h 41 23 (by decide))
  exact CodexBEntradaUnica.termina (ruta f)
    (CodexBEntradaUnica.avanza (CodexBEntradaUnica.base l) f (.inr rfl))
    (CodexBCorteEn3375.corta c _)

theorem queda98 (p : Nudo r 159 x y) (q : Nudo 159 t y w) (g : Nudo t 33279 w b)
    (c : Cita 33279 3375 14 b z) (h : Inicio x) : Minima (cambia x 97 23) := by
  have f := desplaza p 69 23
  have j := desplaza q 41 (peso 16 r+7+23)
  have u := desplaza g 13 (peso 16 159+7+(peso 16 r+7+23))
  have l := inicial (CodexBTrasladoDeFilas.conserva h 97 23 (by decide))
  exact CodexBEntradaUnica.termina (CodexBRutaAbierta.une (ruta f)
    (CodexBRutaAbierta.une (ruta j) (ruta u))) (CodexBEntradaUnica.hasta l f j u)
    (CodexBCorteEn3375.corta c _)

theorem medio (p : Padre t) (h : CodexBCortesPorPadre.intermedio t) :
    ¬Periodo t (2^41*3^23) := by
  obtain ⟨x,z,i,f⟩ := CodexBTrasladoDeFilas.origen p (tres p padres.2.1 rfl)
  have d := desde p h
  obtain ⟨a,u,_⟩ := CodexBOrdenDelCruce.completo d f rfl
  obtain ⟨b,g,c⟩ := separa f
  have l := CodexBOrdenDelCruce.tres d u f
  exact testigo g.1 (CodexBOrdenDelCruce.excluye f ((simple (.dos _ _) _ _).mpr u) l)
    (queda42 g c i)

theorem once (p : Padre r) (h : peso 16 r=11) : ¬Periodo r (2^97*3^23) := by
  obtain ⟨x,z,i,f⟩ := CodexBTrasladoDeFilas.origen p (siete p concreta.1 padres.2.1 rfl)
  have f0 := f
  obtain ⟨y,g,w,q,k⟩ : ∃ y, Nudo r 159 x y ∧ ∃ w, Nudo 159 11935 y w ∧
      lee (final 11935 3375) w z := f0
  obtain ⟨a,u,_⟩ := CodexBOrdenDelCruce.completo concreta k rfl
  obtain ⟨b,b0,c⟩ := separa k
  have l := CodexBOrdenDelCruce.siete concreta u f h
  exact testigo g.1 (CodexBOrdenDelCruce.excluye f ((simple (.dos _ _) _ _).mpr u) l)
    (queda98 g q b0 c i)

end CodexBBitsDelCamino
#print axioms CodexBBitsDelCamino.desplaza
#print axioms CodexBBitsDelCamino.queda42
#print axioms CodexBBitsDelCamino.queda98
#print axioms CodexBBitsDelCamino.medio
#print axioms CodexBBitsDelCamino.once
