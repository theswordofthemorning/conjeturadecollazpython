import CodexBAvocetasBastanLasDosEsquinasExtremas

/- Codex B · R1536 · Avocetas. Cuando el origen desciende, los únicos dos datos necesarios para el tamaño exacto del cuadrado son el primer descenso y la hora del rival en el primer encuentro del origen. -/
namespace CodexBAvocetasElDescensoYLaHoraDelPrimerSocio
open Salidas (T iterar sumar)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasLaFechaDelSocioSePuedeCortar (Espera)
open CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta (Estima riesgos fuera)
open CodexBAvocetasUnCorteExplicitoParaCualquierPrecision (corte)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasLaMismaComparacionTrasElTraslado (equivale)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas opuestos)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasBastanLasDosEsquinasExtremas (Izquierda Derecha extremos entre menor)

def Desciende (n D : ℕ) := iterar D n<n ∧ ∀i<D,n≤ iterar i n

theorem eje : Cita n d 0 ↔ iterar d n<n := by
  constructor
  · rintro ⟨x,a,h⟩
    rw [iterar] at h
    rwa [←h]
  exact fun t=>⟨_,t,by rw [iterar]⟩

theorem derecha : Derecha n D 0 ↔ Desciende n D := by
  constructor
  · intro h
    refine ⟨eje.mp h.1.1,fun i l=>le_of_not_gt fun t=>?_⟩
    exact l.ne (h.1.2 i l.le 0 le_rfl (eje.mpr t)).1
  intro t
  refine ⟨⟨eje.mpr t.1,fun i l j u a=>?_⟩,fun _ _ _=>Nat.zero_le _⟩
  have q : j=0 := by omega
  rw [q] at a
  exact ⟨l.antisymm (le_of_not_gt fun h=>(eje.mp a).not_ge (t.2 _ h)),q⟩

theorem lado (a : Desciende n D) (l : Izquierda n i j) :
    Termina n H ↔ max D j≤H := menor l (derecha.mpr a)

theorem cubre (p : 0<n) (l : n<N) (t : n∉riesgos H N)
    (v : iterar H n<n) : Termina n H := by
  intro d k a
  have u : d≤H := le_of_not_gt fun b=>b.ne
    (a.2 _ b.le _ (Nat.zero_le _) (eje.mpr v)).1
  refine ⟨u,le_of_not_gt fun h=>?_⟩
  have q : Espera d H n := by
    intro x b j c z
    exact (c.trans_lt h).ne (a.2 d le_rfl j (c.trans h.le) ⟨x,b,z⟩).2
  have w : d<H := u.lt_of_ne fun b=>h.not_ge
    (by have r := (a.2 H b.ge 0 (Nat.zero_le _) (eje.mpr v)).2;omega)
  have g := (fuera p l t d).mp ⟨w,q⟩
  obtain ⟨x,b,e⟩ := a.1
  exact g x b k e

end CodexBAvocetasElDescensoYLaHoraDelPrimerSocio
#print axioms CodexBAvocetasElDescensoYLaHoraDelPrimerSocio.eje
#print axioms CodexBAvocetasElDescensoYLaHoraDelPrimerSocio.derecha
#print axioms CodexBAvocetasElDescensoYLaHoraDelPrimerSocio.lado
#print axioms CodexBAvocetasElDescensoYLaHoraDelPrimerSocio.cubre
