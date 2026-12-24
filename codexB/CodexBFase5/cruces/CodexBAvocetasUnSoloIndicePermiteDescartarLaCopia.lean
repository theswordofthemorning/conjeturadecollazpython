import CodexBAvocetasLaFranjaParaCopiarUnPrefijo

/- Codex B · R1732 · Avocetas. La fase superior al corte fuerza la copia y una fase menor o igual se delata al pasar la diferencia de los denominadores. -/
namespace CodexBAvocetasUnSoloIndicePermiteDescartarLaCopia
open CodexBAvocetasDosFraccionesConsecutivas (Par paso)
open CodexBAvocetasUnCertificadoCortoParaCadaAltura (Cubre existe)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono minimo_le)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor inverso positiva multiplica rango suma)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (cambia llega diferente)
open CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos (producto primera segunda)
open CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo (Ajuste)
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo Dentro Ancho)
open CodexBAvocetasQuePuedePasarAntesDeDarLosDosPasos (adelante)
open CodexBAvocetasElPrimerRegresoSeEligeEntreTresPlazos (Regreso espera regla)
open CodexBAvocetasCadaEsperaQueSeDaVuelveEnBloquesAcotados (Repite)
open CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza (techo)
open CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque (por_debajo exacto)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima (Copia subaditivo sin_aumento criterio)
open CodexBAvocetasElSiguientePasoQueCambiaLaFraccionInferior (Salto giro hay_salto)
open CodexBAvocetasLaFranjaParaCopiarUnPrefijo (corte ancho intervalo menor)

theorem inicia (h : Salto d a r b s) (t : Dentro (corte a r b s) 1 i) : Copia d i := by
  apply (criterio ..).mpr
  intro j l
  have p := h.corta
  by_contra! u
  have g : 3^(minimo (i+j)-minimo i)<2^j := by
    by_contra! v
    have c : factor j (minimo (i+j)-minimo i)≤1 := by
      rw [factor,div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast v
    apply u.not_ge
    rw [cambia]
    exact mul_le_of_le_one_right (positiva i _).le c
  have f := adelante (intervalo h.par) (ancho h.par) t
    (show Dentro (corte a r b s) 1 (i+j) from ⟨t.1.trans u,(rango _).2⟩)
    (by omega) g
  omega

theorem pesos_anterior (h : Salto d a r b s) : s≤r := by
  by_contra! e
  have l := h.orden
  have p := h.par.derecha
  have t := h.par.unidad
  have v := Nat.mul_le_mul (show b+1≤a from l) (show r+1≤s from e)
  rw [add_mul,mul_add,one_mul,mul_one] at v
  omega

theorem recorte (h : Salto d a r b s) :
    factor (a-b) (r-s)=factor a r*inverso b s := by
  have t : factor (a-b) (r-s)*factor b s=factor a r := by
    rw [←suma,Nat.sub_add_cancel h.orden.le,Nat.sub_add_cancel (pesos_anterior h)]
  rw [←t,inverso,mul_inv_cancel_right₀ (positiva ..).ne']

theorem rechaza (h : Salto d a r b s) (t : fase i≤corte a r b s) :
    fase i<fase (i+(a-b)) := by
  have p : 1<factor (a-b) (r-s) := by
    rw [recorte h]
    obtain ⟨v,w⟩ := multiplica h.par
    exact v.trans_le (le_mul_of_one_le_right (positiva a r).le w.le)
  have g : fase i<fase i*factor (a-b) (r-s) := lt_mul_of_one_lt_right (positiva ..) p
  rw [corte,←recorte h,le_div_iff₀ (positiva ..)] at t
  exact g.trans_eq (llega ((rango i).1.trans g) t).symm

end CodexBAvocetasUnSoloIndicePermiteDescartarLaCopia
#print axioms CodexBAvocetasUnSoloIndicePermiteDescartarLaCopia.inicia
#print axioms CodexBAvocetasUnSoloIndicePermiteDescartarLaCopia.pesos_anterior
#print axioms CodexBAvocetasUnSoloIndicePermiteDescartarLaCopia.recorte
#print axioms CodexBAvocetasUnSoloIndicePermiteDescartarLaCopia.rechaza
