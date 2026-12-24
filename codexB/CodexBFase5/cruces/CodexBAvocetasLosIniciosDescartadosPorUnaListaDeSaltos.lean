import CodexBAvocetasLasListasQueEmpiezanTarde

/- Codex B · R1585 · Avocetas. Con el paso de una tabla periódica, salvo un conjunto acotado de inicios, todos los puntos de la progresión finita tienen la misma lista y descienden. -/
namespace CodexBAvocetasLosIniciosDescartadosPorUnaListaDeSaltos
open Salidas (T iterar sumar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria)
open CodexBAvocetasDosExtremosDeUnaListaQueSeRepite (Anclas Fila exige)
open CodexBAvocetasUnaSolaCopiaPermiteDecidirLaRepeticion (Repite)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo anterior)
open CodexBAvocetasUnCortePosteriorQueSirveSiempre (plazo)
open CodexBAvocetasElCosteDeRetirarElPlazo (factor)
open CodexBAvocetasUnaDensidadPositivaCalculablePorFecha (inicial)
open CodexBAvocetasUnSoloConjuntoDeExcepcionesParaLosDosRelojes (malos cuantos buenos)
open CodexBAvocetasLaListaCompletaYElCuadroCalculable (lista exacta igual cuadro contiene completa traslada)
open CodexBAvocetasUnaTablaPeriodicaParaLasDosFechas (periodo limite tabla modulo positiva acierta precisa)
open CodexBAvocetasLaLeyDeLaListaCompletaDeEncuentros (ajuste aproxima ley uniforme error)
open Finset Filter Topology
open CodexBPeriodicas (cuenta)
open CodexBDatosPeriodicos (Tabla dif Ajuste Aproximable)
open CodexBMediaComun (media)
open CodexBLeyDeUnaTabla (freq dato)
open CodexBLeyUniformeDatos (Ley existe margen unidad absoluta)
open scoped Classical
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {P : Finset ℕ} {I J : Finset (ℕ × ℕ)}
variable {δ : (Finset (ℕ × ℕ) → Prop) → ℝ} {ε μ : ℝ}
variable {X Y Z₀ : Finset (ℕ × ℕ) → Prop} {F : Finset (Finset (ℕ × ℕ))}
open CodexBAvocetasLaProbabilidadDeUnaListaFueraDeUnCatalogo (catalogo fuera junta)
open CodexBAvocetasUnaListaConDensidadPositiva (masa alguna)
open CodexBAvocetasLasListasQueEmpiezanTarde (Tardia grande)

noncomputable def fallos (B L N : ℕ) :=
  (range (L+1)).biUnion fun j=>(malos B (2*N)).image (fun y=>y-periodo B*j)

theorem suma (t : limite B≤2*N) : 2^B*(fallos B L N).card≤(L+1)*(2*N) := by
  have b : (fallos B L N).card≤(L+1)*(malos B (2*N)).card := by
    unfold fallos
    refine (card_biUnion_le_card_mul _ _ _ (fun _ _=>card_image_le)).trans ?_
    rw [card_range]
  exact (Nat.mul_le_mul_left _ b).trans
    (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ (cuantos t))

theorem bien (h : n<N) (p : periodo B*L≤N) (t : n∉fallos B L N) (r : j≤L) :
    lista (n+periodo B*j)=tabla B n ∧ ∃D,iterar D (n+periodo B*j)<n+periodo B*j := by
  have b := (Nat.mul_le_mul_left _ r).trans p
  have l : n+periodo B*j<2*N := by omega
  have a : n+periodo B*j∉malos B (2*N) := by
    intro u
    exact t (mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_image.mpr ⟨_,u,by simp⟩⟩)
  have q : n+periodo B*j≡n [MOD periodo B] := Nat.add_mul_mod_self_left ..
  exact ⟨(acierta l a).symm.trans (modulo _ q),⟨_,(buenos l a).2.2⟩⟩

theorem conserva (h : n<N) (p : periodo B*L≤N) (t : n∉fallos B L N) (r : j≤L) :
    lista (n+periodo B*j)=lista n := by
  have a := (bien h p t (Nat.zero_le L)).1
  rw [mul_zero,add_zero] at a
  exact (bien h p t r).1.trans a.symm

end CodexBAvocetasLosIniciosDescartadosPorUnaListaDeSaltos
#print axioms CodexBAvocetasLosIniciosDescartadosPorUnaListaDeSaltos.suma
#print axioms CodexBAvocetasLosIniciosDescartadosPorUnaListaDeSaltos.bien
#print axioms CodexBAvocetasLosIniciosDescartadosPorUnaListaDeSaltos.conserva
