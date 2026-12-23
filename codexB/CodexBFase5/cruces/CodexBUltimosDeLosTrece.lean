import CodexBBitsDelCamino

/- Codex B · Para los trece padres opuestos, una sola construcción
   por padre muestra a la vez que se requieren el bit 28 y el trito 67.
   Al cambiar el segundo se pierde precisamente la entrada del 327679. -/
namespace CodexBUltimosDeLosTrece
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBPadresDelCruce CodexBRedDeOmar
open CodexBNudoCorto CodexBTextoDeUves CodexBDosExcepciones
open CodexBSubfamiliasDelCruce CodexBExtremosDeRama CodexBPeriodoPorPadre
open CodexBBitsDelCamino (cambia desplaza)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r t s u x y z a b w : ℕ}

theorem corre (p : Pareja t r) (l : lee (larga 159 t s) x z) :
    lee (larga 159 t s) (cambia x 99 22) (cambia z 1 (peso 16 r+7+66)) := by
  have e := CodexBTrasladoDeFilas.mueve l (2*3^22)
  rw [peso7,show peso 16 159=11 by decide +kernel,show largo (larga 159 t s)=7 from rfl] at e
  rw [cambia,cambia,p.2.2.2.2.1]
  rcases p.2.2.2.2.2 with h|h <;> rw [h] at e ⊢ <;> exact e

theorem largo_minimo (p : Pareja t r) (c : Nudo 327679 159 u x) (l : lee (larga 159 t s) x z)
    (g : Nudo r s a z) (h : Inicio a) : Minima (cambia a 29 66) := by
  have f := desplaza g 1 66
  have d := corre p l
  have i := CodexBOrdenDelCruce.siete p f d (by decide +kernel)
  obtain ⟨j,q,k,v,m⟩ : ∃ j, Nudo 159 159 (cambia x 99 22) j ∧
      ∃ k, Nudo 159 t j k ∧ lee (final t s) k (cambia z 1 (peso 16 r+7+66)) := d
  obtain ⟨o,a1,a2⟩ := separa m
  have u0 := CodexBEntradaUnica.hasta (CodexBTritoUniversal.aislado c) q v a1
  exact CodexBEntradaUnica.cruce f p.2.2.1
    (inicial (CodexBTrasladoDeFilas.conserva h 29 66 (by decide))) a2 u0 i.le

theorem dos_cambios (p : Pareja t r) :
    ∃ a, CodexBNudoDeV.En r a ∧ ¬Minima a ∧ Minima (cambia a 27 67) ∧ Minima (cambia a 29 66) := by
  obtain ⟨u,z,l⟩ := cero (nueve p.1 padres.2.1 rfl)
  have l0 := l
  obtain ⟨x,c,d⟩ : ∃ x, Nudo 327679 159 u x ∧ lee (larga 159 t 3375) x z := l0
  have d0 := d
  obtain ⟨j,_,k,_,e⟩ : ∃ j, Nudo 159 159 x j ∧ ∃ k, Nudo 159 t j k ∧ lee (final t 3375) k z := d0
  obtain ⟨a,g,_,h⟩ := CodexBOrdenDelCruce.completo p e rfl
  have i := CodexBOrdenDelCruce.nueve p g l
  refine ⟨a,g.1,CodexBOrdenDelCruce.excluye ((simple (.dos _ _) _ _).mpr g) l i,
    ?_,largo_minimo p c d g h⟩
  exact CodexBCertificaMinimo.simple (CodexBCorteEn3375.larga g p.2.2.1 67)
    (CodexBExtremosDeRama.base _ (CodexBTrasladoDeFilas.conserva h 27 67 (by decide)))

theorem trece (q : Padre r) (h : CodexBCortesPorPadre.opuesto r) :
    ¬Periodo r (2^27*3^67) ∧ ¬Periodo r (2^28*3^66) := by
  obtain ⟨a,i,l,b,c⟩ := dos_cambios (hasta q h)
  exact ⟨testigo i l b,fun f=>testigo (d:=2^29*3^66) i l c (multiplo f (by decide))⟩

end CodexBUltimosDeLosTrece
#print axioms CodexBUltimosDeLosTrece.corre
#print axioms CodexBUltimosDeLosTrece.largo_minimo
#print axioms CodexBUltimosDeLosTrece.dos_cambios
#print axioms CodexBUltimosDeLosTrece.trece
