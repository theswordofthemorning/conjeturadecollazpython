import CodexBAvocetasLaDobleDesigualdadDelAjuste

/- Codex B · R1548 · Avocetas. Para cualquier par de longitudes de subida y bajada hay una progresión completa de factores altos que cumplen los dos requisitos de divisibilidad del origen y de la cima. -/
namespace CodexBAvocetasLaEleccionDeLaBasePorDosRestos
open Salidas (T iterar sumar)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasLaFechaDelSocioSePuedeCortar (Espera)
open CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta (Estima riesgos fuera)
open CodexBAvocetasUnCorteExplicitoParaCualquierPrecision (corte)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasLaMismaComparacionTrasElTraslado (equivale)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas opuestos)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElErrorDeLosPrimerosBits (diferencia)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLasPrimerasImagenesMaximas (salida antes pleno)
attribute [local irreducible] Reinicios.peso
open CodexBAvocetasElResiduoDeLaImagenSigueDebajo (corto cero)
open CodexBAvocetasLaFranjaQueExigeUnaSubidaMaxima (franja misma)
open CodexBAvocetasUnaFranjaInaccesibleDesdeMenores (no_llega)
open CodexBAvocetasNadieSeAdelantaDuranteLaSubida (libre)
open CodexBAvocetasCincoNivelesDeMargen (ceros)
open Filter Topology
variable {α β γ ε : ℝ}
open CodexBAvocetasDosRazonesCasiIguales (junta razon)
open CodexBAvocetasAjustarElPasoPorUnMultiplo (ajusta)
variable {P Q₀ : Finset ℕ}
open CodexBAvocetasLaDivisibilidadQueConservaCadaDescenso (periodo cumple conserva)
open CodexBAvocetasUnConjuntoDeAlturasCompatibles (valor Lista mueve cantidad sube agrega)
open CodexBAvocetasTantasAlturasComoSeQuiera (Juntas muchas)
open CodexBAvocetasUnaPotenciaComunParaTodasLasAlturas (Alineadas alinea)
open CodexBAvocetasLaDobleDesigualdadDelAjuste (Ajuste entero previo)

theorem inverso (p : A.Coprime B) : ∃x,A*x≡1 [MOD B] := by
  obtain ⟨y,t,u⟩ := Nat.chineseRemainder p 0 1
  obtain ⟨x,rfl⟩ := Nat.modEq_zero_iff_dvd.mp t
  exact ⟨x,u⟩

theorem ambos (K R E : ℕ) : ∃b,2^R*b≡1 [MOD 3^K] ∧ 3^R*b≡1 [MOD 2^E] := by
  have q : Nat.Coprime 2 3 := by decide
  obtain ⟨x,t⟩ := inverso (q.pow R K)
  obtain ⟨y,u⟩ := inverso (q.symm.pow R E)
  obtain ⟨b,f,g⟩ := Nat.chineseRemainder (q.symm.pow K E) x y
  exact ⟨b,(f.mul_left _).trans t,(g.mul_left _).trans u⟩

theorem altas (K R E L : ℕ) : ∃b>L,∀j,
    2^R*(b+(3^K*2^E)*j)≡1 [MOD 3^K] ∧ 3^R*(b+(3^K*2^E)*j)≡1 [MOD 2^E] := by
  obtain ⟨b,t,u⟩ := ambos K R E
  let M := 3^K*2^E
  have p : 0<M := by unfold M;positivity
  refine ⟨b+M*(L+1),?_,fun j=>?_⟩
  · have a := Nat.le_mul_of_pos_left (L+1) p
    omega
  have v : b+M*(L+1)+M*j≡b [MOD M] := by
    rw [add_assoc,←mul_add]
    exact Nat.add_mul_mod_self_left ..
  exact ⟨((v.of_mul_right _).mul_left _).trans t,((v.of_mul_left _).mul_left _).trans u⟩

end CodexBAvocetasLaEleccionDeLaBasePorDosRestos
#print axioms CodexBAvocetasLaEleccionDeLaBasePorDosRestos.inverso
#print axioms CodexBAvocetasLaEleccionDeLaBasePorDosRestos.ambos
#print axioms CodexBAvocetasLaEleccionDeLaBasePorDosRestos.altas
