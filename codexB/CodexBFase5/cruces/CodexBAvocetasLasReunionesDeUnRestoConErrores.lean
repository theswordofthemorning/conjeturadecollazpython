import CodexBAvocetasLaCotaUniformeEnElPrefijo

/- Codex B · R999 · Avocetas. Con cualquier longitud fija del prefijo se puede elegir un único resto y tolerar K por D elevado a cuatro quintos de columnas fallidas, tanto para una pareja como para dos. -/
namespace CodexBAvocetasLasReunionesDeUnRestoConErrores
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad seis)
open CodexBAvocetasUnaExcepcionFijaDePrueba (salida)
open CodexBAvocetasReducirTodoElPeriodo (doble)
open CodexBVentanaTernaria (largo periodo potencia recorta)
open CodexBAvocetasLosVerticesDelArbol (Vertices)
open CodexBAvocetasElPlazoDeLaProgresion (fuerza destino)
open CodexBAvocetasDosComparacionesFijas (pareja dos tablero dos_pisos)
open CodexBAvocetasUnTestEnUnSoloResto (prueba lee reduce)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (clase)
open IgualdadIdentitaria (LlegaA1 Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d e r i j k l m n B D w s t q P : ℕ} {f g : Fila}
open CodexBAvocetasLaUnidadEnElRestoElegido (Codigo factor existe valor)
open CodexBAvocetasHastaElDobleDelNivel (par)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasUnIntervaloDesdeUnResiduo (bajo unidad representa intervalo)
open CodexBAvocetasElAmarreHastaVeinteVecesD (veinte)
open CodexBAvocetasUnTestEnUnSoloResto (pasa)
open CodexBAvocetasLasColumnasDeUnSoloResto (columna cabe)
open CodexBAvocetasCuantasColumnasTieneUnResto (orden coloca)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasUnaVueltaEnLosRestosUno (ajenos ajeno)
open CodexBAvocetasLasComparacionesRotas (rotas rota)
open CodexBAvocetasElRastroDeUnFallo (Toca origen)
open Finset
open CodexBAvocetasDeUnCambioALaLista (cota sigue toca)
open CodexBAvocetasLaEscalaDeLaColumnaRota (Huella unica quita localiza)
open CodexBAvocetasSoloFallosDelMismoResto (lista malas miembro sitia)
open CodexBAvocetasDieciochoPorElModulo (cota_lista)
open CodexBAvocetasLaRespuestaMinoritaria (otros minoria)
open CodexBAvocetasAmbosBitsExigenMuchasColumnas (difiere ambas)
variable {K H : ℕ}
open CodexBAvocetasLaCotaUniformeEnElPrefijo (uniforme fijo cuatro)
open CodexBAvocetasUnaCadenaEnCadaAltura (excluye)
open CodexBAvocetasCertificado (lectura)
open CodexBAvocetasCualquierPrefijoTernario (fija)
variable {R : ℕ → ℕ → ℕ → Bool}
def faltan (R : ℕ → ℕ → ℕ → Bool) (a l t q : ℕ) :=
  (lista a l t).filter fun z=>R (3^(l+t)) q z=false

theorem contiene (u : Respeta f) (v : 0<l) (p : a%3≠0) (t q : ℕ) :
    malas f a l t ⊆ faltan pareja a l t q := by
  intro x b
  obtain ⟨r,e⟩ := mem_filter.mp b
  refine mem_filter.mpr ⟨r,Bool.eq_false_iff.mpr ?_⟩
  obtain ⟨j,g,i,d,rfl⟩ := miembro.mp r
  obtain ⟨h,c⟩ := cabe v p g d
  intro a
  exact excluye u (w:=l+t) (x:=columna _ _ _ _ _) ⟨h,c.le,e⟩ q ((lectura ..).mp a)

theorem menos (a l t q : ℕ) : (faltan pareja a l t q).card≤(faltan dos a l t q).card := by
  apply card_le_card
  intro x b
  obtain ⟨r,e⟩ := mem_filter.mp b
  exact mem_filter.mpr ⟨r,by rw [dos,e];rfl⟩

theorem cero (h : prueba R a l t q=true) : (faltan R a l t q).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x b
  obtain ⟨r,e⟩ := mem_filter.mp b
  obtain ⟨j,g,i,d,rfl⟩ := miembro.mp r
  exact Bool.false_ne_true (e.symm.trans ((lee ..).mp h _ g _ d))

def Acepta (R : ℕ → ℕ → ℕ → Bool) (l K : ℕ) :=
  ∀ H, ∃ t≥H, ∃ a<3^l, a%3≠0 ∧ ∃ q, (faltan R a l t q).card^5≤K^5*(3^(l+t))^4

theorem criterio (v : 0<l) (K : ℕ) :
    (Collatz ↔ Acepta dos l K) ∧ (Collatz ↔ Acepta pareja l K) := by
  have h : Collatz → Acepta dos l K := by
    intro g H
    obtain ⟨t,b,q,r⟩ := fija v (by decide : 1%3≠0) g H
    exact ⟨t,b,1,one_lt_pow₀ (by decide) v.ne',by decide,q,by rw [cero r];simp⟩
  have d : Acepta dos l K → Acepta pareja l K := by
    intro p H
    obtain ⟨t,b,a,c,e,q,r⟩ := p H
    exact ⟨t,b,a,c,e,q,(Nat.pow_le_pow_left (menos ..) _).trans r⟩
  have y : Acepta pareja l K → Collatz := by
    intro p
    by_contra g
    obtain ⟨H,r⟩ := fijo g v K
    obtain ⟨t,b,a,_,e,q,x⟩ := p H
    exact (r t b a e).not_ge ((Nat.pow_le_pow_left (card_le_card
      (contiene (conserva 1) v e t q)) _).trans x)
  exact ⟨⟨h,fun t=>y (d t)⟩,⟨fun t=>d (h t),y⟩⟩

end CodexBAvocetasLasReunionesDeUnRestoConErrores
#print axioms CodexBAvocetasLasReunionesDeUnRestoConErrores.contiene
#print axioms CodexBAvocetasLasReunionesDeUnRestoConErrores.menos
#print axioms CodexBAvocetasLasReunionesDeUnRestoConErrores.cero
#print axioms CodexBAvocetasLasReunionesDeUnRestoConErrores.criterio
