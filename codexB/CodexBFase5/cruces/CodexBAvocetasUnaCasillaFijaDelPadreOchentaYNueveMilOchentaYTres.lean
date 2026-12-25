import CodexBAvocetasLaFronteraExactaDeLaSumaYLaProteccionDeLosRelojes
import CodexBAvocetasUnRectanguloVacioEnTodaLaProgresionDesdeCiertaAltura

/- Codex B · R2082 · Avocetas. Una casilla fija del padre 89083 contiene testigos para todo plazo propio con el socio limitado a 108013 pasos. -/
namespace CodexBAvocetasUnaCasillaFijaDelPadreOchentaYNueveMilOchentaYTres

open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (Ras)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (Extremo)
open CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas (retrocede)
open CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna (Dos paso junta_ambas divide)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Dentro)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasUnRectanguloVacioEnTodaLaProgresionDesdeCiertaAltura (arbitraria)
open CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes (rectangulo)
open CodexBAvocetasLaFronteraExactaDeLaSumaYLaProteccionDeLosRelojes (protegido)
open CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes (exacto)

theorem patron : Dos 16 4 89083 := by
  constructor
  · intro i hi
    interval_cases i <;> decide +kernel
  · refine ⟨158369, by decide +kernel, ?_⟩
    intro i hi
    interval_cases i <;> decide +kernel

theorem recorta {D L n d l : ℕ} (z : Dos D L n) (a : d≤D) (b : l≤L) : Dos d l n :=
  ⟨fun i t=>z.1 i (t.trans a),retrocede z.2 b⟩

theorem padre {n : ℕ} (u : Dos 389 26 n) : n%589824=89083 := by
  have a : Dos 16 4 n := recorta u (by decide) (by decide)
  have e : paso 16 4=589824 := by decide +kernel
  rcases le_total n 89083 with t|t
  · have f := divide a patron t
    rw [e] at f
    exact (Nat.modEq_iff_dvd' t).mpr f
  · have f := divide patron a t
    rw [e] at f
    exact ((Nat.modEq_iff_dvd' t).mpr f).symm

/- Una casilla de 373 bits y 14 tritos en la que aparecen los testigos. -/
def indice : ℕ := 31105732380183429194138355669195483885640500546952580938632927216771444014614856226559731646466022334266639202471756053

def inicio : ℕ := 89083+589824*indice

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem localizada : Dos 389 26 inicio := by
  constructor
  · unfold Ras
    decide +kernel
  · refine ⟨28602413640983341617901937779310854214149047747314482351125988705562677588638548904144601051856783328200942680349895590513145, by decide +kernel, ?_⟩
    decide +kernel

theorem casilla :
    indice<2^373*3^14 ∧ ∀D B : ℕ, ∃j : ℕ,
      let n := 89083+589824*(indice+2^373*3^14*j)
      B<n ∧ ¬Dentro n D 108013 := by
  have tam : paso 389 26=589824*(2^373*3^14) := by decide +kernel
  refine ⟨by decide +kernel,?_⟩
  intro D B
  let a := inicio
  have ha : Dos 389 26 a := localizada
  obtain ⟨n,tn,hn⟩ := arbitraria (max D 389) (108013+1) (max (borde 108013) (max a B))
  have u : Dos 389 26 n := recorta hn (le_max_right ..) (by decide)
  have l : a≤n := (le_max_left a B).trans ((le_max_right ..).trans tn.le)
  have v := divide ha u l
  rw [tam] at v
  obtain ⟨j,ej⟩ := v
  have p : 89083+589824*(indice+2^373*3^14*j)=n := by
    rw [mul_add,←add_assoc,←mul_assoc,←ej]
    exact Nat.add_sub_of_le l
  have testigo : Dos D (108013+1) n := recorta hn (le_max_left ..) le_rfl
  refine ⟨j,?_⟩
  dsimp only
  rw [p]
  exact ⟨(le_max_right a B).trans_lt ((le_max_right ..).trans_lt tn),
    rectangulo (fun g=>protegido.1 ((exacto 108013).1.mpr g))
      testigo.1 testigo.2 ((le_max_left ..).trans_lt tn)⟩

end CodexBAvocetasUnaCasillaFijaDelPadreOchentaYNueveMilOchentaYTres
#print axioms CodexBAvocetasUnaCasillaFijaDelPadreOchentaYNueveMilOchentaYTres.patron
#print axioms CodexBAvocetasUnaCasillaFijaDelPadreOchentaYNueveMilOchentaYTres.recorta
#print axioms CodexBAvocetasUnaCasillaFijaDelPadreOchentaYNueveMilOchentaYTres.padre
#print axioms CodexBAvocetasUnaCasillaFijaDelPadreOchentaYNueveMilOchentaYTres.localizada
#print axioms CodexBAvocetasUnaCasillaFijaDelPadreOchentaYNueveMilOchentaYTres.casilla
